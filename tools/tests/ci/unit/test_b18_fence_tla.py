"""Model suite: the writer-fence model (formal specification), checked by TLC.

  * the full model (all three layers, stale restores, hostname clash, foreign transaction, crashes)
    passes every invariant, NoDoubleSign included;
  * each layer alone passes the invariants the plan's table assigns it (l1_only, l2_only, l3_only);
  * each mutant fails with its named invariant (the plan's seven, arm_ignores_lease against both of
    its invariants, plus release_without_successor for divergence D2);
  * each witness is reachable: full cutover, full rollback, a stale restore with all layers (the
    restored host arms, and the full config shows it cannot double-sign), the stale restore with L1
    removed in which two hosts both sign, and L3's window.

A missing Java or jar FAILS (it never skips), and so does a jar that is not the pinned v1.7.4.
Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain cache <dir of PATH java>/../tla2tools.jar.
Workers (shared, _fv.tlc_workers): passing cfgs use TLC_WORKERS or the available CPUs; mutants and witnesses use one.
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _fv  # noqa: E402  the one TLC launcher: identical runs reused, pass-mode workers (shared)

TOOLS = Path(__file__).resolve().parents[3]
FV = TOOLS / "writer_fence_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# cfg suffix -> (MUTANT value, invariant it must violate). Typed from plan 9.5's mutant table.
MUTANTS = {
    "arm_ignores_lease": ("arm_ignores_lease", "LeaseSafe"),
    "arm_ignores_lease_released": ("arm_ignores_lease", "ReleasedNeverArms"),
    "claim_without_release": ("claim_without_release", "LeaseSafe"),
    "arm_state_travels": ("arm_state_travels", "ArmedHere"),
    "host_id_is_hostname": ("host_id_is_hostname", "IdIsNotName"),
    "epoch_constant": ("epoch_constant", "EpochMonotonic"),
    "accounting_skipped": ("accounting_skipped", "SplitBrainBounded"),
    "allowlist_two_hosts": ("allowlist_two_hosts", "SignerSafe"),
    "release_without_successor": ("release_without_successor", "LeaseSafe"),
}
PLAN_MUTANTS = {"arm_ignores_lease", "claim_without_release", "arm_state_travels", "host_id_is_hostname",
                "epoch_constant", "accounting_skipped", "allowlist_two_hosts"}
WITNESSES = {
    "cutover": "W_cutover",
    "rollback": "W_rollback",
    "stale_restore": "W_stale_restore",
    "stale_two_signers": "W_stale_two_signers",
    "l3_window": "W_l3_window",
}
# passing cfg -> (L1, L2, L3, invariants it must check)
PASSING = {
    "full": ("TRUE", "TRUE", "TRUE", {"SignerSafe", "LeaseSafe", "ReleasedNeverArms", "SplitBrainBounded", "ArmedHere",
                                      "EpochMonotonic", "IdIsNotName", "NoDoubleSign"}),
    "l1_only": ("TRUE", "FALSE", "FALSE", {"SignerSafe"}),
    "l2_only": ("FALSE", "TRUE", "FALSE", {"LeaseSafe", "ReleasedNeverArms"}),
    "l3_only": ("FALSE", "FALSE", "TRUE", {"SplitBrainBounded"}),
}


def _lane_cache() -> Path | None:
    """The toolchain jar cache: $LANE_ROOT/tla2tools.jar beside $LANE_ROOT/bin/java, which env-i puts
    first on PATH. HOME is wiped in the unit step, so this is where the jar is found there."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java)")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the writer-fence model cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, f"{jar} is not the pinned tla2tools.jar v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused (the registry
    # runs these cfgs too); passing cfgs at _fv.pass_workers(), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"WriterFence_{cfg}.cfg", "WriterFence.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B18_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present_and_names_its_invariant() -> None:
    names = {p.name for p in FV.glob("WriterFence_*.cfg")}
    want = {f"WriterFence_{c}.cfg" for c in PASSING}
    want |= {f"WriterFence_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"WriterFence_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    assert PLAN_MUTANTS <= {mutant for mutant, _ in MUTANTS.values()}
    for name, (mutant, inv) in MUTANTS.items():
        text = (FV / f"WriterFence_mutant_{name}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{mutant}"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == [inv]
    for name, inv in WITNESSES.items():
        text = (FV / f"WriterFence_witness_{name}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == [inv]
    for name, (l1, l2, l3, invs) in PASSING.items():
        text = (FV / f"WriterFence_{name}.cfg").read_text(encoding="utf-8")
        assert f"L1 = {l1}" in text and f"L2 = {l2}" in text and f"L3 = {l3}" in text and 'MUTANT = "none"' in text
        assert invs <= set(re.findall(r"^INVARIANT (\w+)$", text, re.M)), name
    stale = (FV / "WriterFence_witness_stale_two_signers.cfg").read_text(encoding="utf-8")
    assert "L1 = FALSE" in stale and "L2 = TRUE" in stale and "L3 = TRUE" in stale   # only L1 removed


@pytest.mark.parametrize("cfg", sorted(PASSING))
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    assert f"Invariant {MUTANTS[mutant][1]} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The unit step wipes $HOME, so the jar must be found at the cache beside the lane's PATH java."""
    lane = tmp_path / "m0_lane_root"
    (lane / "bin").mkdir(parents=True)
    (lane / "bin" / "java").symlink_to(shutil.which("java") or "/usr/bin/java")
    (lane / "tla2tools.jar").write_bytes(b"placeholder")
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", f"{lane / 'bin'}:{os.environ.get('PATH', '')}")
    assert not (FV / "tla2tools.jar").is_file(), "a jar inside the fv dir would mask the lane lookup"
    assert _jar() == lane / "tla2tools.jar"
    # and the placeholder is refused by the pin
    with pytest.raises(AssertionError, match="not the pinned"):
        tlc("full", tmp_path / "run")


def test_missing_jar_fails(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    empty = tmp_path / "nojava"
    (empty / "bin").mkdir(parents=True)
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", str(empty / "bin"))
    with pytest.raises(pytest.fail.Exception):
        _jar()
    with pytest.raises(pytest.fail.Exception):
        _java()
