"""Shared TLC helper for unit tests (formal specification, model suite).

    run(model_dir, cfg) -> Result
    expect_pass(model_dir, cfg) -> Result
    expect_violation(model_dir, cfg, invariant) -> Result
    expect_witness(model_dir, cfg, invariant=None) -> Result

Toolchain rules (section 3.4 decision 19): a missing Java or a missing / unpinned
tla2tools.jar FAILS the calling test through pytest.fail. Nothing here ever skips.

Jar lookup order: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <model dir>/tla2tools.jar, $HOME/tla2tools.jar,
then the toolchain cache beside the PATH java (<dir of java>/../tla2tools.jar, symlink not
resolved: lane_setup.sh links $LANE_ROOT/bin/java and caches the jar at $LANE_ROOT). The first
existing file is used and must match the pinned sha256 (v1.7.4, tools/tests/ci/toolchain setup).

Each run copies the model's .tla/.cfg files into a fresh temp dir and passes a per-run -metadir
there, so no states/ directory or trace file is ever left in the tree. Each run prints one
TIMING-REPORT line (label fv:<dir>/<cfg>) through tools/tests/ci/timing.py:report and adds its
seconds to TLC_SECONDS[<dir>]; both are report-only (rule X-12: no wall-clock literal fails a run).

One TLC run per identical input per pytest session (shared, 2026-12-01). Every TLC launch in the
unit suite goes through tlc_completed() (run() here and the tlc() helper of each test_*_tla.py). It
reuses the completed raw result (return code, stdout, stderr) of an identical earlier run in the
same process; each test still applies its own assertion to that result. "Identical" is
content-addressed and fail-closed (run_key): the bytes of every .tla and .cfg TLC can load from the
model dir (the work dir holds exactly those bytes, overlays included; nothing else is copied), the
model dir's resolved path, the cfg and spec names, the bytes of the jar TLC runs (a private copy,
re-checked against the pin) and of a CommunityModules.jar beside it, the java binary's identity, the
full TLC/JVM argument list (workers included) and the process environment except PYTEST_* names.
Never cached: a timeout, a killed or crashed run, any return code other than TLC's verdict codes
(0 with the "No error" line; 10-14 with TLC's "Finished in" line), a run whose java identity
cannot be read, and any run() call with an injected java lookup or environment. A cached result is
only served to a call whose timeout is at least the cached run's own seconds. In memory only: no
sharing across processes (pytest-xdist workers simply do not share) and nothing on disk across
jobs. FV_TLC_REUSE=0 (or any value other than 1/on/true/yes) turns reuse off for the process;
reuse_disabled() does the same for a block. One line FV_TLC_REUSE ... is printed when the process
exits (summary_line()).

TLC workers (tlc_workers()): runs whose expected verdict is "no error" (expect_pass, the passing
cfgs of each test_*_tla.py) use TLC_WORKERS when it is a positive integer, else the CPUs available
to this process (affinity, bounded by the cgroup v2 cpu.max or v1 cfs quota; unreadable quota -> 1;
fallback 1). Exhaustive breadth-first checking finds an error iff one is reachable at any worker
count, and a completed run's distinct-state count is the reachable set, so that verdict is
worker-neutral. Runs that expect a violation (mutants, witnesses, derived cfgs, and run() by
default) stay at -workers 1: with more workers the first violation found, and its trace, can
differ, and tests assert on the named invariant and on traces.

The spec module of a cfg is the longest <Module>.tla in the dir whose stem equals the cfg stem or
prefixes it followed by "_" (KillPresent.cfg -> KillPresent.tla, KillPresent_MC_mutant_x.cfg ->
KillPresent_MC.tla, IntentLifecycle_mutant_x.cfg -> IntentLifecycle.tla). Pass spec= to override.

PROOFS.tsv (tools/tests/ci/fv/PROOFS.tsv) is the registry of every tools/*_fv/ directory;
load_proofs() and registry_problems() are the pieces test_fv_registry.py uses, with an
injectable tools root so a planted tree can be checked.
"""
from __future__ import annotations

import atexit
import contextlib
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Callable, Iterator, Mapping

import pytest

sys.path.append(str(Path(__file__).resolve().parents[1]))
import timing as ci_timing  # noqa: E402  tools/tests/ci/timing.py: report-only (rule X-12)

TOOLS = Path(__file__).resolve().parents[3]
PROOFS_TSV = TOOLS / "tests" / "ci" / "fv" / "PROOFS.tsv"
JAR_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
PASS_LINE = "Model checking completed. No error has been found."
_VIOLATED = re.compile(r"Invariant (\w+) is violated")
_STATS = re.compile(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found", re.M)
_INVARIANT_LINE = re.compile(r"^\s*INVARIANTS?\s+(.+)$", re.M)
TLC_SECONDS: dict[str, float] = {}  # model dir name -> TLC seconds this process (report-only)

Which = Callable[[str], "str | None"]


# --------------------------------------------------------------------------- toolchain

def find_java(which: Which = shutil.which) -> str:
    java = which("java")
    if not java:
        pytest.fail("java not found on PATH: TLC proofs cannot run, so this test cannot pass (never a skip)")
    return java


def _lane_cache(which: Which) -> Path | None:
    java = which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


_VERIFIED_JARS: dict[tuple[str, int, int, int], tuple[str, bytes, Path | None]] = {}
_JAR_POOL_DIR: Path | None = None


def _verified_jar(jar: Path) -> tuple[str, bytes, Path | None]:
    """Read and SHA-256 verify ``jar`` once per immutable (realpath, size, mtime_ns, ino).

    Any stat change (new file, overwrite, size/mtime change) forces a fresh read and hash check.
    Also keeps a private 0444 copy in a process-local temp dir so ``_launch`` can hardlink it
    instead of writing 20 MB to disk on every TLC invocation.
    """
    global _JAR_POOL_DIR
    real = os.path.realpath(jar)
    st = os.stat(real)
    sig = (real, st.st_size, st.st_mtime_ns, st.st_ino)
    with _GUARD:
        cached = _VERIFIED_JARS.get(sig)
    if cached is not None:
        return cached
    data = Path(real).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != JAR_SHA256:
        pytest.fail(f"{jar} is not the pinned tla2tools.jar v1.7.4 (sha256 {digest} != {JAR_SHA256})")
    ro_copy: Path | None = None
    with _GUARD:
        if sig in _VERIFIED_JARS:
            return _VERIFIED_JARS[sig]
        try:
            if _JAR_POOL_DIR is None:
                _JAR_POOL_DIR = Path(tempfile.mkdtemp(prefix="fv-jar-pool-"))
                atexit.register(shutil.rmtree, _JAR_POOL_DIR, True)
            cand = _JAR_POOL_DIR / f"tla2tools_{len(_VERIFIED_JARS)}.jar"
            cand.write_bytes(data)
            os.chmod(cand, 0o444)
            ro_copy = cand
        except OSError:
            ro_copy = None
        entry = (digest, data, ro_copy)
        _VERIFIED_JARS[sig] = entry
        return entry


def find_jar(model_dir: Path | None = None, environ: Mapping[str, str] | None = None,
             home: Path | None = None, which: Which = shutil.which) -> Path:
    env = os.environ if environ is None else environ
    home_dir = Path(env.get("HOME") or Path.home()) if home is None else home
    candidates = [env.get("TLA_TOOLS_JAR"), env.get("TLA2TOOLS_JAR"),
                  (Path(model_dir) / "tla2tools.jar") if model_dir else None,
                  home_dir / "tla2tools.jar", _lane_cache(which)]
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            jar = Path(candidate)
            _verified_jar(jar)
            return jar
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " TLC proofs cannot run, so this test cannot pass (never a skip)")


# --------------------------------------------------------------------------- running TLC

@dataclass(frozen=True)
class Result:
    model_dir: Path
    spec: str
    cfg: str
    returncode: int
    output: str
    violated: tuple[str, ...] = field(default=())

    @property
    def passed(self) -> bool:
        return self.returncode == 0 and PASS_LINE in self.output and not self.violated

    @property
    def stats(self) -> tuple[str, str] | None:
        found = _STATS.findall(self.output)
        return found[-1] if found else None

    def tail(self, n: int = 3000) -> str:
        return f"[{self.model_dir.name}/{self.cfg} on {self.spec} rc={self.returncode}]\n{self.output[-n:]}"


def spec_for(model_dir: Path, cfg: str) -> str:
    stem = Path(cfg).stem
    best = ""
    for tla in Path(model_dir).glob("*.tla"):
        s = tla.stem
        if (stem == s or stem.startswith(s + "_")) and len(s) > len(best):
            best = s
    if not best:
        pytest.fail(f"no .tla in {model_dir} matches cfg {cfg} (stem or stem_ prefix)")
    return best + ".tla"


def cfg_invariants(model_dir: Path, cfg: str) -> list[str]:
    text = (Path(model_dir) / cfg).read_text(encoding="utf-8")
    text = "\n".join(line.split("\\*", 1)[0] for line in text.splitlines())
    names: list[str] = []
    for match in _INVARIANT_LINE.findall(text):
        names.extend(match.split())
    return names


# --------------------------------------------------------------------------- one run per identical input

REUSE_ENV = "FV_TLC_REUSE"        # unset/1/on/true/yes: reuse on; any other value: off (every call runs TLC)
WORKERS_ENV = "TLC_WORKERS"       # positive integer: workers for pass-mode runs; unset/"auto": derived from CPUs
KEY_VERSION = "fv-tlc-key-1"
VERDICT_RC = {0: "pass", 10: "assumption", 11: "deadlock", 12: "safety", 13: "liveness", 14: "assert"}
_FINISHED = re.compile(r"^Finished in \S+", re.M)
_ENV_IGNORED_PREFIXES = ("PYTEST_",)  # PYTEST_CURRENT_TEST changes per test and is not read by TLC
_REUSE_ON = ("", "1", "on", "true", "yes")
CGROUP_ROOT = Path("/sys/fs/cgroup")
PROC_SELF_CGROUP = Path("/proc/self/cgroup")
SUMMARY_FORMAT = ("FV_TLC_REUSE reuse={reuse} runs={runs} hits={hits} uncached={uncached} "
                  "tlc_seconds={tlc_seconds:.1f} saved_seconds={saved_seconds:.1f} workers={workers} "
                  "pass_workers={pass_workers} workers_source={workers_source} entries={entries} cached_kb={cached_kb}")


@dataclass(frozen=True)
class Completed:
    """The raw outcome of one TLC process (or of the identical earlier run it reuses)."""
    returncode: int
    stdout: str
    stderr: str
    seconds: float  # wall seconds of the TLC process that produced this outcome
    reused: bool = False
    key: str = ""

    @property
    def output(self) -> str:
        return self.stdout + self.stderr


@dataclass
class ReuseStats:
    runs: int = 0          # TLC processes started
    hits: int = 0          # calls answered from an identical completed run
    uncached: int = 0      # TLC processes whose outcome was not cacheable (crash, kill, timeout, unknown rc)
    tlc_seconds: float = 0.0
    saved_seconds: float = 0.0
    cached_bytes: int = 0
    workers: set = field(default_factory=set)  # -workers values in the argv of TLC processes really started


STATS = ReuseStats()
_CACHE: dict[str, Completed] = {}
_KEY_LOCKS: dict[str, threading.Lock] = {}
_GUARD = threading.Lock()
_FORCED_OFF = [0]  # depth of reuse_disabled() blocks


def reuse_enabled(environ: Mapping[str, str] | None = None) -> bool:
    env = os.environ if environ is None else environ
    return _FORCED_OFF[0] == 0 and env.get(REUSE_ENV, "").strip().lower() in _REUSE_ON


@contextlib.contextmanager
def reuse_disabled() -> Iterator[None]:
    """Every TLC call inside the block starts TLC (for tests about what a real run does)."""
    with _GUARD:
        _FORCED_OFF[0] += 1
    try:
        yield
    finally:
        with _GUARD:
            _FORCED_OFF[0] -= 1


def _cgroup_quota(cgroup_root: Path, proc_cgroup: Path) -> tuple[int | None, str]:
    """Whole CPUs allowed by the cgroup CPU quota (integer floor, at least 1): (None, "none") when unlimited
    or absent; (None, "invalid") when a quota file exists but is not a positive quota over a positive period
    (the caller then uses 1). Integer arithmetic only, so no quota size can overflow; any OverflowError is
    still caught (review r1 S2)."""
    rel_v2, rel_v1 = None, None
    try:
        for line in proc_cgroup.read_text(encoding="utf-8").splitlines():
            parts = line.split(":", 2)
            if len(parts) == 3 and parts[0] == "0" and parts[1] == "":
                rel_v2 = parts[2]
            elif len(parts) == 3 and "cpu" in parts[1].split(","):
                rel_v1 = parts[2]
    except OSError:
        pass
    limits: list[int] = []

    def cpus(quota: int, period: int) -> int:
        if quota <= 0 or period <= 0:
            raise ValueError(f"quota {quota} period {period}")
        return max(1, quota // period)

    def walk(base: Path, rel: str | None) -> list[Path]:
        out = [base]
        if rel and rel.strip("/"):
            node = base / rel.strip("/")
            while node != base and base in node.parents:
                out.append(node)
                node = node.parent
        return out

    try:
        for d in walk(cgroup_root, rel_v2):
            f = d / "cpu.max"
            if f.is_file():
                quota, period = f.read_text(encoding="utf-8").split()[:2]
                if quota != "max":
                    limits.append(cpus(int(quota), int(period)))
        for name in ("cpu,cpuacct", "cpu"):
            for d in walk(cgroup_root / name, rel_v1):
                q, p = d / "cpu.cfs_quota_us", d / "cpu.cfs_period_us"
                if q.is_file() and p.is_file():
                    quota = int(q.read_text(encoding="utf-8").strip())
                    if quota > 0:
                        limits.append(cpus(quota, int(p.read_text(encoding="utf-8").strip())))
    except (OSError, ValueError, ZeroDivisionError, OverflowError):
        return None, "invalid"
    return (min(limits), "quota") if limits else (None, "none")


def available_cpus(cgroup_root: Path = CGROUP_ROOT, proc_cgroup: Path = PROC_SELF_CGROUP,
                   affinity: Callable[[], int] | None = None) -> tuple[int, str]:
    """CPUs this process may use: the affinity set (os.cpu_count() where there is none), bounded by
    the cgroup CPU quota (floored, at least 1). An unreadable quota -> 1; nothing readable -> 1."""
    try:
        if affinity is not None:
            n, source = int(affinity()), "affinity"
        elif hasattr(os, "sched_getaffinity"):
            n, source = len(os.sched_getaffinity(0)), "affinity"
        else:
            n, source = int(os.cpu_count() or 0), "cpu_count"
    except (OSError, ValueError, TypeError):
        n, source = 0, "fallback"
    if n < 1:
        n, source = 1, "fallback"
    quota, why = _cgroup_quota(Path(cgroup_root), Path(proc_cgroup))
    if why == "invalid":
        return 1, "cgroup-invalid"
    if quota is not None and quota < n:
        return quota, "cgroup"
    return n, source


def tlc_workers(environ: Mapping[str, str] | None = None, cgroup_root: Path = CGROUP_ROOT,
                proc_cgroup: Path = PROC_SELF_CGROUP) -> tuple[int, str]:
    """Workers for a pass-mode run: TLC_WORKERS when a positive integer ("env"), 1 when it is set
    to anything else but "auto" ("env-invalid"), else available_cpus()."""
    env = os.environ if environ is None else environ
    raw = (env.get(WORKERS_ENV) or "").strip()
    if raw and raw.lower() != "auto":
        return (int(raw), "env") if raw.isdigit() and int(raw) >= 1 else (1, "env-invalid")
    return available_cpus(cgroup_root, proc_cgroup)


def pass_workers() -> int:
    """tlc_workers() for this process. Nothing is recorded here: the summary line reports the -workers
    values of the TLC processes really started (_launch) and derives pass_workers/workers_source again
    when it is printed, so a test that monkeypatches TLC_WORKERS cannot leak into it (review r1 S1)."""
    return tlc_workers()[0]


_JAVA_IDS: dict[tuple, str | None] = {}


def java_identity(java: str) -> str | None:
    """The java binary's resolved path, launcher sha256, JVM image stat and `java -version` text.
    None when it cannot be read (the run then goes ahead without reuse)."""
    try:
        real = os.path.realpath(java)
        st = os.stat(real)
        modules = Path(real).parent.parent / "lib" / "modules"
        mst = os.stat(modules) if modules.is_file() else None
        probe = (real, st.st_size, st.st_mtime_ns, st.st_ino,
                 (mst.st_size, mst.st_mtime_ns, mst.st_ino) if mst else None)
    except OSError:
        return None
    with _GUARD:
        if probe in _JAVA_IDS:
            return _JAVA_IDS[probe]
    try:
        launcher = hashlib.sha256(Path(real).read_bytes()).hexdigest()
        ver = subprocess.run([java, "-version"], capture_output=True, text=True, timeout=60)
        ident = None if ver.returncode != 0 else json.dumps(
            [real, launcher, probe[1:], ver.stdout + ver.stderr])
    except (OSError, subprocess.SubprocessError):
        ident = None
    with _GUARD:
        _JAVA_IDS[probe] = ident
    return ident


DEFAULT_JVM_XMX = "-Xmx1024m"


def tlc_argv(java: str, run_root: str, cfg: str, spec: str, workers: int, jvm_args: tuple[str, ...] = (),
             community: bool = False) -> list[str]:
    """The one TLC command line. The run's temp paths sit under run_root (metadir, private
    java.io.tmpdir so a concurrent TLC cannot touch the standard modules it unpacks, the jar copy).
    A CommunityModules.jar found beside the jar is put on -cp explicitly (review r1 D1): the old -jar
    launchers loaded it through the manifest Class-Path, and a spec that extends a community module
    must find it, not depend on how the JVM treats Class-Path under -cp.
    When jvm_args sets no heap cap (-Xmx / -XX:MaxRAMPercentage / -XX:MaxHeapSize), DEFAULT_JVM_XMX
    caps each JVM so concurrent xdist workers stay inside the runner's MemoryMax cgroup ceiling."""
    classpath = f"{run_root}/jar/tla2tools.jar" + (f"{os.pathsep}{run_root}/jar/CommunityModules.jar" if community else "")
    has_heap_cap = any(
        a.startswith(("-Xmx", "-XX:MaxRAMPercentage", "-XX:MaxHeapSize"))
        for a in jvm_args
    )
    heap_args = () if has_heap_cap else (DEFAULT_JVM_XMX,)
    return [java, "-XX:+UseParallelGC", *heap_args, *jvm_args, f"-Djava.io.tmpdir={run_root}/javatmp",
            "-cp", classpath, "tlc2.TLC", "-workers", str(int(workers)), "-cleanup",
            "-metadir", f"{run_root}/meta", "-config", cfg, spec]


def model_files(model_dir: Path, overlay: Mapping[str, str] | None = None) -> dict[str, bytes]:
    """Exactly the files TLC can load from the model dir (top-level .tla modules and .cfg files),
    with overlay files added or replaced. Nothing else (README, scripts, states/, subdirs) is copied."""
    files = {p.name: p.read_bytes() for p in sorted(Path(model_dir).iterdir())
             if p.is_file() and p.suffix in (".tla", ".cfg")}
    for name, text in (overlay or {}).items():
        if not name or name != Path(name).name or name.startswith("."):
            pytest.fail(f"overlay file name {name!r} must be a plain file name")
        files[name] = text.encode("utf-8")
    return files


def _env_for_key(environ: Mapping[str, str]) -> list[tuple[str, str]]:
    return sorted((k, v) for k, v in environ.items() if not k.startswith(_ENV_IGNORED_PREFIXES))


def run_key(model_dir: Path, cfg: str, spec: str, files: Mapping[str, bytes], jar_sha: str,
            community_sha: str | None, java_id: str, workers: int, jvm_args: tuple[str, ...],
            environ: Mapping[str, str]) -> str:
    h = hashlib.sha256()

    def put(tag: str, value: str | bytes) -> None:
        b = value if isinstance(value, bytes) else value.encode("utf-8")
        h.update(f"{tag}:{len(b)}:".encode("utf-8") + b)

    put("version", KEY_VERSION)
    put("dir", str(Path(model_dir).resolve()))
    for name in sorted(files):
        put("file", name)
        put("sha256", hashlib.sha256(files[name]).hexdigest())
    put("jar", jar_sha)
    put("community", community_sha or "absent")
    put("java", java_id)
    put("argv", json.dumps(tlc_argv("<java>", "<run>", cfg, spec, workers, tuple(jvm_args), community_sha is not None)))
    put("env", json.dumps(_env_for_key(environ)))
    return h.hexdigest()


def cacheable(done: Completed) -> bool:
    """Only TLC's own verdicts: 0 with the no-error line, or a violation code (10-14), each with
    TLC's closing "Finished in" line. A crash, kill, parse/eval failure or unknown code is not."""
    out = done.output
    if done.returncode == 0:
        return PASS_LINE in out and bool(_FINISHED.search(out))
    return done.returncode in VERDICT_RC and bool(_FINISHED.search(out))


def _key_lock(key: str) -> threading.Lock:
    with _GUARD:
        return _KEY_LOCKS.setdefault(key, threading.Lock())


def _launch(model_dir: Path, cfg: str, spec: str, files: Mapping[str, bytes], jar_bytes: bytes,
            community_bytes: bytes | None, java: str, workers: int, jvm_args: tuple[str, ...],
            timeout: float, key: str, jar_ro_path: Path | None = None) -> Completed:
    run_root = Path(tempfile.mkdtemp(prefix="fv-run-"))
    started = time.perf_counter()
    try:
        work = run_root / model_dir.name
        work.mkdir()
        for name, data in files.items():  # the bytes that were hashed are the bytes TLC reads
            (work / name).write_bytes(data)
        (run_root / "jar").mkdir()
        dst_jar = run_root / "jar" / "tla2tools.jar"
        linked = False
        if jar_ro_path is not None and jar_ro_path.is_file():
            try:
                os.link(jar_ro_path, dst_jar)
                linked = True
            except OSError:
                linked = False
        if not linked:
            dst_jar.write_bytes(jar_bytes)
        if community_bytes is not None:
            (run_root / "jar" / "CommunityModules.jar").write_bytes(community_bytes)
        (run_root / "javatmp").mkdir()
        cmd = tlc_argv(java, str(run_root), cfg, spec, workers, jvm_args, community_bytes is not None)
        used = int(cmd[cmd.index("-workers") + 1])  # what TLC is really given (review r1 S1)
        with _GUARD:
            STATS.workers.add(used)
        try:
            proc = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            with _GUARD:
                STATS.runs += 1
                STATS.uncached += 1
                STATS.tlc_seconds += time.perf_counter() - started
            raise
    finally:
        shutil.rmtree(run_root, ignore_errors=True)
    took = time.perf_counter() - started
    with _GUARD:
        STATS.runs += 1
        STATS.tlc_seconds += took
    return Completed(proc.returncode, proc.stdout, proc.stderr, took, False, key)


def tlc_completed(model_dir: Path | str, cfg: str, spec: str, *, java: str, jar: Path | str, workers: int = 1,
                  jvm_args: tuple[str, ...] = (), overlay: Mapping[str, str] | None = None,
                  timeout: float = 600, reuse: bool = True) -> Completed:
    """Run TLC on <model_dir>/<cfg> with <spec> (or reuse the identical completed run of this
    process). Raises subprocess.TimeoutExpired on a timeout (never cached). The caller checks the
    jar pin first; the private copy TLC runs is checked again here."""
    model_dir = Path(model_dir)
    jvm_args = tuple(jvm_args)
    files = model_files(model_dir, overlay)
    jar_sha, jar_bytes, jar_ro_path = _verified_jar(Path(jar))
    community = Path(jar).with_name("CommunityModules.jar")  # the jar manifest's Class-Path
    community_bytes = community.read_bytes() if community.is_file() else None
    community_sha = hashlib.sha256(community_bytes).hexdigest() if community_bytes is not None else None
    java_id = java_identity(java)
    key = run_key(model_dir, cfg, spec, files, jar_sha, community_sha, java_id or "unknown", workers,
                  jvm_args, os.environ)
    if not (reuse and reuse_enabled() and java_id is not None):
        done = _launch(model_dir, cfg, spec, files, jar_bytes, community_bytes, java, workers, jvm_args,
                       timeout, key, jar_ro_path=jar_ro_path)
        if not cacheable(done):
            with _GUARD:
                STATS.uncached += 1
        _print_run(model_dir, cfg, workers, done, stored=False)
        return done
    with _key_lock(key):
        with _GUARD:
            hit = _CACHE.get(key)
        if hit is not None and hit.seconds <= timeout:
            with _GUARD:
                STATS.hits += 1
                STATS.saved_seconds += hit.seconds
            done = replace(hit, reused=True)
            _print_run(model_dir, cfg, workers, done, stored=True)
            return done
        done = _launch(model_dir, cfg, spec, files, jar_bytes, community_bytes, java, workers, jvm_args,
                       timeout, key, jar_ro_path=jar_ro_path)
        stored = cacheable(done)
        with _GUARD:
            if stored:
                if key not in _CACHE:
                    STATS.cached_bytes += len(done.stdout.encode("utf-8")) + len(done.stderr.encode("utf-8"))
                _CACHE[key] = done
            else:
                STATS.uncached += 1
        _print_run(model_dir, cfg, workers, done, stored=stored)
        return done


def _print_run(model_dir: Path, cfg: str, workers: int, done: Completed, stored: bool) -> None:
    print(f"FV_TLC_RUN dir={Path(model_dir).name} cfg={cfg} workers={workers} rc={done.returncode} "
          f"reused={int(done.reused)} cached={int(stored)} seconds={done.seconds:.2f} key={done.key[:12]}")


def summary_line(stats: ReuseStats | None = None, entries: int | None = None,
                 environ: Mapping[str, str] | None = None, derived: tuple[int, str] | None = None) -> str:
    """workers: the -workers values TLC processes were really started with; pass_workers and
    workers_source: what tlc_workers() derives for this process when the line is printed (at exit, after
    every test monkeypatch is undone)."""
    s = STATS if stats is None else stats
    pass_n, source = tlc_workers(environ) if derived is None else derived
    return SUMMARY_FORMAT.format(
        reuse="on" if reuse_enabled(environ) else "off", runs=s.runs, hits=s.hits, uncached=s.uncached,
        tlc_seconds=s.tlc_seconds, saved_seconds=s.saved_seconds,
        workers=",".join(str(n) for n in sorted(s.workers)) or "-",
        pass_workers=pass_n, workers_source=source,
        entries=len(_CACHE) if entries is None else entries, cached_kb=(s.cached_bytes + 1023) // 1024)


@atexit.register
def _print_summary_at_exit() -> None:
    if STATS.runs or STATS.hits:
        stream = sys.__stdout__ or sys.stdout
        try:
            stream.write("\n" + summary_line() + "\n")
            stream.flush()
        except (OSError, ValueError):
            pass


# --------------------------------------------------------------------------- the registry's runner

def run(model_dir: Path | str, cfg: str, spec: str | None = None, timeout: int = 600,
        which: Which = shutil.which, environ: Mapping[str, str] | None = None, workers: int = 1) -> Result:
    model_dir = Path(model_dir)
    if not (model_dir / cfg).is_file():
        pytest.fail(f"cfg missing: {model_dir / cfg}")
    spec = spec or spec_for(model_dir, cfg)
    java = find_java(which)
    jar = find_jar(model_dir, environ=environ, which=which)
    reuse = which is shutil.which and environ is None  # an injected lookup is a fault test: never reuse
    started = time.perf_counter()
    try:
        done = tlc_completed(model_dir, cfg, spec, java=java, jar=jar, workers=workers, timeout=timeout, reuse=reuse)
    except subprocess.TimeoutExpired:
        took = time.perf_counter() - started
        TLC_SECONDS[model_dir.name] = TLC_SECONDS.get(model_dir.name, 0.0) + took
        ci_timing.report(f"fv:{model_dir.name}/{cfg}", took)
        pytest.fail(f"TLC timed out after {timeout}s on {model_dir.name}/{cfg}")
    if not done.reused:  # report-only: TLC seconds this process actually spent
        TLC_SECONDS[model_dir.name] = TLC_SECONDS.get(model_dir.name, 0.0) + done.seconds
        ci_timing.report(f"fv:{model_dir.name}/{cfg}", done.seconds)
    out = done.output
    result = Result(model_dir, spec, cfg, done.returncode, out, tuple(_VIOLATED.findall(out)))
    print(f"FV_TLC dir={model_dir.name} spec={spec} cfg={cfg} rc={result.returncode} "
          f"verdict={'PASS' if result.passed else 'VIOLATED:' + ','.join(result.violated) if result.violated else 'FAIL'} "
          f"stats={result.stats} workers={workers} reused={int(done.reused)}")
    return result


def expect_pass(model_dir: Path | str, cfg: str, spec: str | None = None) -> Result:
    """A passing cfg: the verdict "no error" is worker-neutral, so it runs at pass_workers()."""
    result = run(model_dir, cfg, spec, workers=pass_workers())
    assert result.passed, "expected TLC to pass\n" + result.tail()
    return result


def expect_violation(model_dir: Path | str, cfg: str, invariant: str, spec: str | None = None) -> Result:
    """The cfg (a mutant) must be rejected by exactly the named invariant."""
    listed = cfg_invariants(Path(model_dir), cfg)
    assert invariant in listed, f"{cfg} does not check {invariant} (lists {listed})"
    result = run(model_dir, cfg, spec)
    assert result.returncode != 0, "expected a violation, TLC exited 0\n" + result.tail()
    assert result.violated == (invariant,), f"expected only {invariant} violated, got {result.violated}\n" + result.tail()
    return result


def expect_witness(model_dir: Path | str, cfg: str, invariant: str | None = None, spec: str | None = None) -> Result:
    """A witness cfg checks one W_ predicate that says 'this outcome never happens'; TLC
    violating it shows the outcome is reachable."""
    listed = cfg_invariants(Path(model_dir), cfg)
    if invariant is None:
        if len(listed) != 1:
            pytest.fail(f"witness cfg {cfg} must check exactly one invariant, lists {listed}")
        invariant = listed[0]
    return expect_violation(model_dir, cfg, invariant, spec)


# --------------------------------------------------------------------------- registry

PROOF_COLUMNS = ("dir", "spec", "passing", "mutants", "witnesses", "model_based_test", "money_path", "note")
DEFERRED = "MUTANT-DEFERRED:"
NO_MODEL = "NO-TLA-MODEL:"


@dataclass(frozen=True)
class ProofRow:
    dir: str
    spec: str
    passing: tuple[str, ...]
    mutants: tuple[tuple[str, str], ...]
    witnesses: tuple[tuple[str, str], ...]
    model_based_test: str
    money_path: str
    note: str


def _cells(raw: str) -> tuple[str, ...]:
    raw = raw.strip()
    return () if raw in ("", "-") else tuple(c.strip() for c in raw.split(",") if c.strip())


def _pairs(raw: str, where: str) -> tuple[tuple[str, str], ...]:
    out = []
    for cell in _cells(raw):
        if cell.count("=") != 1:
            raise ValueError(f"{where}: entry {cell!r} is not cfg=Invariant")
        cfg, inv = (x.strip() for x in cell.split("="))
        out.append((cfg, inv))
    return tuple(out)


def load_proofs(path: Path = PROOFS_TSV) -> list[ProofRow]:
    lines = [ln for ln in Path(path).read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("#")]
    header = tuple(lines[0].split("\t"))
    if header != PROOF_COLUMNS:
        raise ValueError(f"PROOFS.tsv header {header} != {PROOF_COLUMNS}")
    rows = []
    for n, line in enumerate(lines[1:], start=2):
        cols = line.split("\t")
        if len(cols) != len(PROOF_COLUMNS):
            raise ValueError(f"PROOFS.tsv line {n}: {len(cols)} columns, want {len(PROOF_COLUMNS)}")
        d, spec, passing, mutants, witnesses, mbt, money, note = cols
        rows.append(ProofRow(d.strip(), spec.strip(), _cells(passing), _pairs(mutants, f"line {n}"),
                             _pairs(witnesses, f"line {n}"), mbt.strip(), money.strip(), note.strip()))
    return rows


def discover_fv_dirs(tools_dir: Path = TOOLS) -> list[str]:
    return sorted(p.name for p in Path(tools_dir).glob("*_fv") if p.is_dir())


def registry_problems(tools_dir: Path = TOOLS, proofs: Path = PROOFS_TSV) -> list[str]:
    """Every tools/*_fv/ dir has exactly one row; every file a row names exists; a row with a
    model has a passing cfg and either a mutant or a MUTANT-DEFERRED note; a row without a model
    says so. repo root = tools_dir.parent (model_based_test paths are repo-relative)."""
    tools_dir = Path(tools_dir)
    repo = tools_dir.parent
    problems: list[str] = []
    try:
        rows = load_proofs(proofs)
    except (OSError, ValueError) as exc:
        return [f"PROOFS.tsv unreadable: {exc}"]
    seen: dict[str, int] = {}
    for row in rows:
        seen[row.dir] = seen.get(row.dir, 0) + 1
    on_disk = set(discover_fv_dirs(tools_dir))
    for d in sorted(on_disk - set(seen)):
        problems.append(f"tools/{d}/ has no PROOFS.tsv row")
    for d, count in sorted(seen.items()):
        if count > 1:
            problems.append(f"{d}: {count} PROOFS.tsv rows (want 1)")
        if d not in on_disk:
            problems.append(f"{d}: PROOFS.tsv row names a directory that is not on disk")
    for row in rows:
        base = tools_dir / row.dir
        if row.dir not in on_disk:
            continue
        if row.model_based_test not in ("", "-") and not (repo / row.model_based_test).is_file():
            problems.append(f"{row.dir}: model_based_test {row.model_based_test} missing")
        if row.spec in ("", "-"):
            if not row.note.startswith(NO_MODEL):
                problems.append(f"{row.dir}: no spec and the note does not start with {NO_MODEL}")
            if list(base.glob("*.tla")):
                problems.append(f"{row.dir}: holds a .tla but its row has no spec")
            if row.passing or row.mutants or row.witnesses:
                problems.append(f"{row.dir}: cfgs listed without a spec")
            continue
        if not (base / row.spec).is_file():
            problems.append(f"{row.dir}: spec {row.spec} missing")
        if not row.passing:
            problems.append(f"{row.dir}: no passing cfg")
        if not row.mutants and not row.note.startswith(DEFERRED):
            problems.append(f"{row.dir}: no mutant cfg and the note does not start with {DEFERRED}")
        for cfg in row.passing:
            if not (base / cfg).is_file():
                problems.append(f"{row.dir}: passing cfg {cfg} missing")
        for kind, pairs in (("mutant", row.mutants), ("witness", row.witnesses)):
            for cfg, inv in pairs:
                if not (base / cfg).is_file():
                    problems.append(f"{row.dir}: {kind} cfg {cfg} missing")
                    continue
                if inv not in cfg_invariants(base, cfg):
                    problems.append(f"{row.dir}: {kind} cfg {cfg} does not check {inv}")
                if kind == "witness" and not inv.startswith("W_"):
                    problems.append(f"{row.dir}: witness invariant {inv} is not named W_*")
    return problems
