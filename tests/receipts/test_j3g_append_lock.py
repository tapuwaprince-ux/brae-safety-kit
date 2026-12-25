"""Cross-process exclusive locking tests for append_money_record.

Defect on 99187164 (reproduced by the suite reviewer, regression repro):
the writer's read-tail -> compute -> append ran under a threading.Lock only, so
two processes forked the chain (two rows with one seq, the second's prev_hash
stale) and, on an absent journal, both wrote a genesis row.

Proved here by running processes, not by reading code:
  * a deterministic interleaving (process B paused inside its append, after it
    has read the tail; process A appends meanwhile) forks the chain without the
    lock and cannot with it (A waits, then refuses at the bound; B completes);
  * the same on an absent journal: exactly one genesis row;
  * N processes x M appends released together by a barrier (no sleeps as
    synchronisation): every record present exactly once, seq contiguous, and the
    chain verifies with verify_chain and with suite independent reference
    verifier (test_j3a_hash_chain_hardening.reference_ok);
  * a writer SIGKILLed while holding the lock (and mid-record) releases it; the
    next writer proceeds and recovers the torn tail;
  * the lock wait is bounded, derived and settable, and on timeout the writer
    refuses (MoneyJournalLockTimeout) and leaves the journal unchanged;
  * readers never take, wait on or create the lock: verify_settled returns while
    another process holds it, and a reader loop beside running writers and a
    recovery never raises and never reports a healthy chain as broken.

Every journal lives under this test's tmp dir (asserted); BRAE_SAFETY_JOURNAL_PATH
is pointed there too, so even a default-path call cannot reach a real journal.
"""
from __future__ import annotations

import hashlib
import json
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

import pytest

UNIT = Path(__file__).resolve().parent
TOOLS = UNIT.parents[1] / "tools"
for p in (str(TOOLS), str(UNIT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import money_hash_chain as mhc  # noqa: E402
from test_j3a_hash_chain_hardening import reference_ok  # noqa: E402  (suite independent verifier)

ZERO = "0" * 64

WORKER = r'''
import json, os, sys
from pathlib import Path
sys.path.insert(0, os.environ["J3G_TOOLS"])
import money_hash_chain as mhc
mhc.LOCK_WAIT_FLOOR_S = float(os.environ.get("J3G_FLOOR", "5"))
mhc.LOCK_WAIT_CEILING_S = float(os.environ.get("J3G_CEIL", "30"))

def out(obj):
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()

mode, path = sys.argv[1], Path(sys.argv[2])
tmp = Path(os.environ["J3G_TMP"]).resolve()
assert str(path.resolve()).startswith(str(tmp) + os.sep), (path, tmp)
assert Path(os.environ["BRAE_SAFETY_JOURNAL_PATH"]).resolve() == path.resolve()

if mode == "pause":
    # Block inside the append at the first compute_entry_hash call: on 99187164 that is
    # after the tail was read (or the genesis decision taken); with the fix it is under the lock.
    real = mhc.compute_entry_hash
    state = {"n": 0}
    def hooked(*a, **k):
        state["n"] += 1
        if state["n"] == 1:
            out({"paused": True})
            sys.stdin.readline()
        return real(*a, **k)
    mhc.compute_entry_hash = hooked
    e = mhc.append_money_record("J3G_B", {"who": "B"}, source="j3g", path=path)
    out({"ok": True, "seq": e["seq"], "hash": e["entry_hash"]})
elif mode == "append":
    count = int(sys.argv[3])
    if len(sys.argv) > 4 and sys.argv[4] == "barrier":
        out({"ready": os.getpid()})
        sys.stdin.readline()
    for i in range(count):
        try:
            e = mhc.append_money_record("J3G", {"pid": os.getpid(), "i": i}, source="j3g", path=path)
            out({"ok": True, "seq": e["seq"], "hash": e["entry_hash"]})
        except Exception as exc:
            out({"ok": False, "error": type(exc).__name__, "detail": str(exc)[:200]})
elif mode == "hold":
    with mhc._writer_lock(path, 5.0):
        if len(sys.argv) > 3 and sys.argv[3] == "torn":
            fd = os.open(path, os.O_WRONLY | os.O_APPEND)
            os.write(fd, b'{"seq":99,"ts":"2026-12-01T00:00:00Z","record_type":"TORN')
            os.close(fd)
        out({"held": True})
        sys.stdin.readline()
'''


@pytest.fixture
def jpath(tmp_path, monkeypatch):
    j = tmp_path / "j" / "money_journal_chain.jsonl"
    j.parent.mkdir()
    monkeypatch.setenv("BRAE_SAFETY_JOURNAL_PATH", str(j))
    monkeypatch.delenv("BRAE_SAFETY_JOURNAL_LOCK_WAIT_S", raising=False)
    assert str(j.resolve()).startswith(str(tmp_path.resolve()) + os.sep)
    assert mhc._journal_path().resolve() == j.resolve()
    return j


def _env(j: Path, tmp_path: Path, **extra) -> dict:
    env = dict(os.environ)
    env.update({"J3G_TOOLS": str(TOOLS), "J3G_TMP": str(tmp_path), "BRAE_SAFETY_JOURNAL_PATH": str(j),
                "PYTHONDONTWRITEBYTECODE": "1"})
    env.update({k: str(v) for k, v in extra.items()})
    return env


def _spawn(j: Path, tmp_path: Path, *args: str, **extra) -> subprocess.Popen:
    return subprocess.Popen([sys.executable, "-B", "-c", WORKER, *args], env=_env(j, tmp_path, **extra),
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def _line(proc: subprocess.Popen) -> dict:
    raw = proc.stdout.readline()
    assert raw, f"worker exited early: rc={proc.poll()} stderr={proc.stderr.read()[-2000:]}"
    return json.loads(raw)


def _seed(j: Path, n: int) -> None:
    for i in range(n):
        mhc.append_money_record("SEED", {"i": i}, source="j3g_seed", path=j)


def _rows(j: Path) -> list:
    return [json.loads(ln) for ln in j.read_text(encoding="utf-8").splitlines() if ln.strip()]


def _assert_chain(j: Path) -> list:
    v = mhc.verify_chain(path=j)
    assert v["ok"] is True, v
    assert reference_ok(j.read_bytes())
    rows = _rows(j)
    assert [r["seq"] for r in rows] == list(range(len(rows))), [r["seq"] for r in rows]
    assert sum(1 for r in rows if r["prev_hash"] == ZERO) == 1
    return rows


# ------------------------------------------------------- deterministic fork / double genesis


def _paused_interleaving(j: Path, tmp_path: Path) -> tuple:
    """B pauses inside its append; A appends (bound 0.5 s); then B is released."""
    b = _spawn(j, tmp_path, "pause", str(j), J3G_FLOOR=0.5, J3G_CEIL=1.0)
    try:
        assert _line(b) == {"paused": True}
        a = subprocess.run([sys.executable, "-B", "-c", WORKER, "append", str(j), "1"],
                           env=_env(j, tmp_path, J3G_FLOOR=0.5, J3G_CEIL=1.0, BRAE_SAFETY_JOURNAL_LOCK_WAIT_S=0.5),
                           capture_output=True, text=True, timeout=60)
        a_res = json.loads(a.stdout.strip().splitlines()[-1])
        b.stdin.write("go\n")
        b.stdin.flush()
        b_res = _line(b)
        assert b.wait(timeout=60) == 0, b.stderr.read()[-2000:]
    finally:
        if b.poll() is None:
            b.kill()
    return a_res, b_res


def test_repro_d1_nolock_paused_writer_cannot_fork_the_chain(jpath, tmp_path):
    _seed(jpath, 2)  # genesis + seq 1, 2
    a_res, b_res = _paused_interleaving(jpath, tmp_path)
    rows = _assert_chain(jpath)  # red on 99187164: two rows with seq 3, prev_hash mismatch
    assert b_res["ok"] is True and b_res["seq"] == 3
    # A ran while B held the lock: it must have refused (record NOT booked), never appended unlocked.
    assert a_res == {"ok": False, "error": "MoneyJournalLockTimeout", "detail": a_res.get("detail")}
    assert "NOT appended" in a_res["detail"]
    assert len(rows) == 4
    # A's refusal also left a trace for callers that swallow the exception.
    refusals = jpath.with_name(jpath.name + ".refusals~").read_text(encoding="utf-8").splitlines()
    assert any(json.loads(r)["error"] == "MoneyJournalLockTimeout" for r in refusals)


def test_repro_d1_nolock_two_writers_on_absent_journal_write_one_genesis(jpath, tmp_path):
    assert not jpath.exists()
    a_res, b_res = _paused_interleaving(jpath, tmp_path)
    rows = _assert_chain(jpath)  # red on 99187164: two seq-0 GENESIS rows
    assert [r["record_type"] for r in rows] == ["GENESIS", "J3G_B"]
    assert a_res["ok"] is False and a_res["error"] == "MoneyJournalLockTimeout"


# ------------------------------------------------------------------- stress (barrier start)


@pytest.mark.parametrize("start", ["absent", "seeded"])
def test_repro_d1_nolock_stress_processes_x_appends(jpath, tmp_path, start):
    n_procs, m_appends = 4, 25
    if start == "seeded":
        _seed(jpath, 3)
    before = _rows(jpath) if jpath.exists() else []
    procs = [_spawn(jpath, tmp_path, "append", str(jpath), str(m_appends), "barrier") for _ in range(n_procs)]
    try:
        for p in procs:
            assert "ready" in _line(p)
        for p in procs:  # the barrier: every worker is imported and waiting before any starts
            p.stdin.write("go\n")
            p.stdin.flush()
        results = []
        for p in procs:
            for _ in range(m_appends):
                results.append(_line(p))
            assert p.wait(timeout=120) == 0, p.stderr.read()[-2000:]
    finally:
        for p in procs:
            if p.poll() is None:
                p.kill()
    assert all(r["ok"] for r in results), [r for r in results if not r["ok"]][:3]
    rows = _assert_chain(jpath)
    assert rows[: len(before)] == before  # nothing that was there is lost or rewritten
    new = rows[len(before):] if before else rows[1:]
    assert len(new) == n_procs * m_appends
    hashes = [r["entry_hash"] for r in new]
    assert sorted(hashes) == sorted(r["hash"] for r in results)  # every record exactly once
    assert len(set(hashes)) == len(hashes)


def test_two_recoveries_racing_produce_one_event(jpath, tmp_path):
    _seed(jpath, 2)
    good = jpath.read_bytes()
    with open(jpath, "ab") as fh:
        fh.write(b'{"seq":3,"ts":"2026-12-01T00:0')
    procs = [_spawn(jpath, tmp_path, "append", str(jpath), "1", "barrier") for _ in range(3)]
    try:
        for p in procs:
            assert "ready" in _line(p)
        for p in procs:
            p.stdin.write("go\n")
            p.stdin.flush()
        results = [_line(p) for p in procs]
        for p in procs:
            assert p.wait(timeout=60) == 0
    finally:
        for p in procs:
            if p.poll() is None:
                p.kill()
    assert all(r["ok"] for r in results), results
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good)
    assert [r["record_type"] for r in rows[3:]].count(mhc.RECOVERY_RECORD_TYPE) == 1
    assert len(rows) == 3 + 1 + 3
    q = [json.loads(x) for x in jpath.with_name(jpath.name + ".quarantine~").read_text().splitlines()]
    assert [r["row"] for r in q] == ["event", "audited"]


def test_threads_in_one_process_serialise(jpath):
    errors = []

    def work(k):
        try:
            for i in range(15):
                mhc.append_money_record("THREAD", {"k": k, "i": i}, path=jpath)
        except Exception as exc:  # pragma: no cover - reported below
            errors.append(repr(exc))

    ts = [threading.Thread(target=work, args=(k,)) for k in range(6)]
    for t in ts:
        t.start()
    for t in ts:
        t.join(timeout=120)
    assert not errors
    rows = _assert_chain(jpath)
    assert len(rows) == 1 + 6 * 15


# ----------------------------------------------------------------- lock file, crash, timeout


def test_lock_is_a_sidecar_never_the_journal_and_never_deleted(jpath):
    _seed(jpath, 1)
    lock = jpath.with_name(jpath.name + ".wlock~")
    assert mhc.LOCK_SUFFIX == ".wlock~"
    st = os.lstat(lock)
    assert st.st_size == 0 and os.path.isfile(lock) and not os.path.islink(lock)
    ino = st.st_ino
    _seed(jpath, 3)
    assert os.lstat(lock).st_ino == ino  # the same inode for every writer, never replaced
    assert sorted(os.listdir(jpath.parent)) == sorted([jpath.name, lock.name])


def test_sigkilled_holder_releases_the_lock_and_its_torn_record_is_recovered(jpath, tmp_path):
    _seed(jpath, 2)
    good = jpath.read_bytes()
    h = _spawn(jpath, tmp_path, "hold", str(jpath), "torn")
    try:
        assert _line(h) == {"held": True}
        os.kill(h.pid, signal.SIGKILL)
        assert h.wait(timeout=30) == -signal.SIGKILL
    finally:
        if h.poll() is None:
            h.kill()
    assert not jpath.read_bytes().endswith(b"\n")  # the killed writer left a torn record
    e = mhc.append_money_record("AFTER_KILL", {"x": 1}, path=jpath)
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good)  # every valid record kept
    assert rows[3]["record_type"] == mhc.RECOVERY_RECORD_TYPE and e["seq"] == 4


def test_lock_wait_times_out_and_refuses_with_journal_unchanged(jpath, tmp_path, monkeypatch):
    _seed(jpath, 1)
    before = jpath.read_bytes()
    monkeypatch.setattr(mhc, "LOCK_WAIT_FLOOR_S", 0.3)
    h = _spawn(jpath, tmp_path, "hold", str(jpath))
    try:
        assert _line(h) == {"held": True}
        t0 = time.monotonic()
        with pytest.raises(mhc.MoneyJournalLockTimeout, match="NOT appended"):
            mhc.append_money_record("BLOCKED", {"x": 1}, path=jpath, lock_wait_s=0.3)
        waited = time.monotonic() - t0
        assert 0.3 <= waited < 5.0, waited
        assert jpath.read_bytes() == before
        # a reader does not wait on the writer lock
        t0 = time.monotonic()
        v = mhc.verify_settled(jpath)
        assert v["ok"] is True and time.monotonic() - t0 < 2.0
    finally:
        h.kill()
        h.wait(timeout=30)
    mhc.append_money_record("UNBLOCKED", {"x": 2}, path=jpath)
    _assert_chain(jpath)


def test_lock_wait_bound_is_derived_bounded_and_settable(monkeypatch):
    monkeypatch.delenv(mhc.LOCK_WAIT_ENV, raising=False)
    monkeypatch.setattr(mhc, "_HOLDS", __import__("collections").deque(maxlen=64))
    derived = (mhc.LOCK_WAIT_OVERLAPPING_WRITERS * mhc.LOCK_WAIT_RECOVERY_FACTOR
               * mhc.LOCK_WAIT_HOLD_SEED_S * mhc.LOCK_WAIT_SAFETY)
    want = min(max(derived, mhc.LOCK_WAIT_FLOOR_S), mhc.LOCK_WAIT_CEILING_S)
    assert mhc.lock_wait_bound_s() == want
    assert mhc.LOCK_WAIT_FLOOR_S <= want <= mhc.LOCK_WAIT_CEILING_S
    # settable, but always clamped to [floor, ceiling]
    monkeypatch.setenv(mhc.LOCK_WAIT_ENV, "12")
    assert mhc.lock_wait_bound_s() == 12.0
    monkeypatch.setenv(mhc.LOCK_WAIT_ENV, "0.01")
    assert mhc.lock_wait_bound_s() == mhc.LOCK_WAIT_FLOOR_S
    monkeypatch.setenv(mhc.LOCK_WAIT_ENV, "1e9")
    assert mhc.lock_wait_bound_s() == mhc.LOCK_WAIT_CEILING_S
    for bad in ("abc", "nan", "inf", "-3", "0", " "):
        monkeypatch.setenv(mhc.LOCK_WAIT_ENV, bad)
        assert mhc.lock_wait_bound_s() == want, bad
    monkeypatch.delenv(mhc.LOCK_WAIT_ENV)
    assert mhc.lock_wait_bound_s(7) == 7.0
    # slow disk observed in this process -> the bound grows (to the ceiling at most)
    mhc._HOLDS.append(0.2)
    grown = min(max(mhc.LOCK_WAIT_OVERLAPPING_WRITERS * mhc.LOCK_WAIT_RECOVERY_FACTOR * 0.2
                    * mhc.LOCK_WAIT_SAFETY, mhc.LOCK_WAIT_FLOOR_S), mhc.LOCK_WAIT_CEILING_S)
    assert mhc.lock_wait_bound_s() == grown > want


def test_measured_append_hold_is_covered_by_the_bound(jpath, monkeypatch):
    """Measurement for the derivation (printed for the report) and a sanity check on the seed."""
    monkeypatch.setattr(mhc, "_HOLDS", __import__("collections").deque(maxlen=64))
    _seed(jpath, 1)
    mhc._HOLDS.clear()
    t_new = []
    for i in range(40):
        t0 = time.perf_counter()
        mhc.append_money_record("MEASURE", {"i": i}, path=jpath)
        t_new.append(time.perf_counter() - t0)
    holds = sorted(mhc._HOLDS)
    # what the code did before: one buffered write, no fsync, no lock
    raw = jpath.with_name("raw_baseline.jsonl")
    t_old = []
    line = json.dumps({"x": "y" * 300}) + "\n"
    for _ in range(40):
        t0 = time.perf_counter()
        with open(raw, "a", encoding="utf-8") as fh:
            fh.write(line)
        t_old.append(time.perf_counter() - t0)
    t_new.sort()
    t_old.sort()
    stats = {
        "append_new_p50_ms": round(t_new[len(t_new) // 2] * 1000, 3),
        "append_new_max_ms": round(t_new[-1] * 1000, 3),
        "hold_p50_ms": round(holds[len(holds) // 2] * 1000, 3),
        "hold_max_ms": round(holds[-1] * 1000, 3),
        "write_no_fsync_p50_ms": round(t_old[len(t_old) // 2] * 1000, 3),
        "write_no_fsync_max_ms": round(t_old[-1] * 1000, 3),
        "bound_s": mhc.lock_wait_bound_s(),
        "platform": sys.platform,
    }
    print("J3G_MEASURE " + json.dumps(stats, sort_keys=True))
    # the bound covers the longest legitimate hold (a recovery ~ 4 fsyncs) many times over
    assert mhc.lock_wait_bound_s() >= mhc.LOCK_WAIT_OVERLAPPING_WRITERS * mhc.LOCK_WAIT_RECOVERY_FACTOR * holds[-1]


def test_lock_file_or_directory_not_writable_refuses(jpath, tmp_path):
    if hasattr(os, "geteuid") and os.geteuid() == 0:
        pytest.skip("root ignores permissions")
    _seed(jpath, 1)
    before = jpath.read_bytes()
    lock = jpath.with_name(jpath.name + ".wlock~")
    os.chmod(lock, 0o444)
    try:
        with pytest.raises(mhc.MoneyJournalLockError):
            mhc.append_money_record("NOPE", {}, path=jpath)
    finally:
        os.chmod(lock, 0o644)
    assert jpath.read_bytes() == before
    os.unlink(lock)  # test only: a read-only directory with no lock file yet
    os.chmod(jpath.parent, 0o555)
    try:
        with pytest.raises(mhc.MoneyJournalLockError):
            mhc.append_money_record("NOPE", {}, path=jpath)
    finally:
        os.chmod(jpath.parent, 0o755)
    assert jpath.read_bytes() == before


def test_symlinked_lock_file_refuses(jpath, tmp_path):
    _seed(jpath, 1)
    lock = jpath.with_name(jpath.name + ".wlock~")
    os.unlink(lock)
    other = tmp_path / "elsewhere.lock"
    other.write_bytes(b"")
    os.symlink(other, lock)
    with pytest.raises(mhc.MoneyJournalLockError):
        mhc.append_money_record("NOPE", {}, path=jpath)


# ------------------------------------------------------------------- readers beside writers


def test_readers_create_nothing_and_take_no_lock(jpath):
    _seed(jpath, 2)
    os.unlink(jpath.with_name(jpath.name + ".wlock~"))
    listing = sorted(os.listdir(jpath.parent))
    for fn in (mhc.verify_chain, mhc.verify_settled, mhc.chain_status, mhc.writer_events_summary):
        fn(jpath)
    mhc.verify_only(jpath)
    assert sorted(os.listdir(jpath.parent)) == listing


def test_reader_loop_beside_writers_and_a_recovery(jpath, tmp_path):
    _seed(jpath, 2)
    fd = os.open(jpath, os.O_WRONLY | os.O_APPEND)
    os.write(fd, b'{"seq":3,"ts":"2026-12-01T00:00:00Z","rec')  # a torn tail the writers will recover
    os.close(fd)
    listing = set(os.listdir(jpath.parent))
    procs = [_spawn(jpath, tmp_path, "append", str(jpath), "15", "barrier") for _ in range(3)]
    verdicts, raised = [], []
    try:
        for p in procs:
            assert "ready" in _line(p)
        for p in procs:
            p.stdin.write("go\n")
            p.stdin.flush()
        done = threading.Event()
        drain_errors = []

        def drain():
            try:
                for p in procs:
                    for _ in range(15):
                        res = _line(p)
                        if not res.get("ok"):
                            drain_errors.append(res)
                    p.wait(timeout=120)
            except BaseException as exc:  # noqa: BLE001  (reported below; never leave the reader spinning)
                drain_errors.append(repr(exc))
            finally:
                done.set()

        t = threading.Thread(target=drain)
        t.start()
        while not done.is_set():
            try:
                v = mhc.verify_settled(jpath)
                verdicts.append((v.get("ok"), v.get("fault"), v.get("entries")))
            except Exception as exc:  # pragma: no cover - the assertion below reports it
                raised.append(repr(exc))
        t.join(timeout=120)
    finally:
        for p in procs:
            if p.poll() is None:
                p.kill()
    assert not raised
    assert not drain_errors, drain_errors[:3]
    assert verdicts, "the reader never ran"
    # Before the recovery the journal really is torn (malformed_line, true); once any
    # reader has seen the healed chain it never again sees it broken, and entries only grow.
    first_ok = next((i for i, v in enumerate(verdicts) if v[0] is True), None)
    after = verdicts[first_ok:] if first_ok is not None else []
    assert all(v[0] is True for v in after), [v for v in after if v[0] is not True][:3]
    assert all(v[1] == "malformed_line" for v in (verdicts[:first_ok] if first_ok is not None else verdicts))
    counts = [v[2] for v in after]
    assert counts == sorted(counts)
    _assert_chain(jpath)
    # the reader created nothing (the writers' own sidecars are expected)
    extra = set(os.listdir(jpath.parent)) - listing
    assert extra <= {jpath.name + ".quarantine~", jpath.name + ".wlock~"}, extra
