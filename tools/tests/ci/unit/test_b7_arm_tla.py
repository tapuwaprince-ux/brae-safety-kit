"""Model: the arm-gate TLA+ model (formal specification), checked by TLC.

  * the model passes (NoBuy, TrimNeedsBoth, ArmNeedsChecks, StaleArmIsOff, DisarmAlways and the extras);
  * the rollback slice passes every invariant but StaleArmIsOff (README: rollback);
  * each mutant fails with its named invariant;
  * each witness is violated (its condition is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned
tla2tools.jar (tools/tests/ci/toolchain setup: v1.7.4, sha256 below).
Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain cache <dir of PATH java>/../tla2tools.jar (see _lane_cache).
The jar and Java helpers are copied from model test_b5_tla.py (not imported: it is not on main).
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
FV = TOOLS / "banking_arm_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

MUTANTS = {
    "entry_skips_arm_bit": "NoBuy",
    "sha_not_compared": "StaleArmIsOff",
    "unknown_as_true": "ArmNeedsChecks",
    "trims_arm_only": "TrimNeedsBoth",
    "reader_flag_only": "TrimNeedsBoth",
    "disarm_needs_checks": "DisarmAlways",
    "arm_bit_first": "LimitReasonFirst",
}
WITNESSES = {
    "armed_trim_signed": "W_armed_trim_signed",
    "deployed_trim_refused": "W_deployed_trim_refused",
    "rollback_rearms": "W_rollback_rearms",
}
PASSING = ["model", "rollback"]
SAFETY = ["NoBuy", "TrimNeedsBoth", "ArmNeedsChecks", "StaleArmIsOff", "DisarmAlways"]
# Keeps every run small for the unit job's budget (the model is about 32K-40K distinct states).
MAX_DISTINCT = 500_000


def _lane_cache() -> Path | None:
    """The toolchain jar cache. toolchain setup writes the pinned jar to $LANE_ROOT/tla2tools.jar and
    links $LANE_ROOT/bin/java, which env-i puts first on PATH. The unit step's `lane_setup.sh plant`
    then wipes $HOME (and restores the jar only when M0_JAR_CACHE is set, which CI may not
    do), and env-i passes no variable naming LANE_ROOT. So the cache is found beside the PATH java,
    without resolving the symlink. The sha256 pin below still decides whether it is acceptable."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " item 7.2 cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: item 7.2 cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 600) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused; passing cfgs
    # at _fv.pass_workers(), mutants and witnesses at one worker (a test below reads the trace).
    done = _fv.tlc_completed(FV, f"ArmGate_{cfg}.cfg", "ArmGate.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B7_ARM_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    if stats:
        assert int(stats[-1][1].replace(",", "")) < MAX_DISTINCT, f"{cfg}: state space grew past {MAX_DISTINCT}"
    return out


def _cfg(name: str) -> str:
    return (FV / f"ArmGate_{name}.cfg").read_text(encoding="utf-8")


def _body(text: str, drop: tuple[str, ...]) -> list[str]:
    """cfg lines without the comment line and the lines that select the variant."""
    return [ln for ln in text.splitlines() if not ln.startswith("\\*") and not ln.strip().startswith(drop)]


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("ArmGate_*.cfg")}
    want = {f"ArmGate_{c}.cfg" for c in PASSING}
    want |= {f"ArmGate_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"ArmGate_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, inv in MUTANTS.items():
        text = _cfg(f"mutant_{m}")
        assert f'MUTANT = "{m}"' in text and f"INVARIANT {inv}\n" in text
    for w, inv in WITNESSES.items():
        text = _cfg(f"witness_{w}")
        assert 'MUTANT = "none"' in text and f"INVARIANT {inv}\n" in text


def test_main_cfg_checks_every_safety_invariant() -> None:
    line = next(ln for ln in _cfg("model").splitlines() if ln.startswith("INVARIANT "))
    assert set(SAFETY) <= set(line.split()[1:])
    assert 'MUTANT = "none"' in _cfg("model") and "ROLLBACK = FALSE" in _cfg("model")


def test_mutants_change_only_the_selected_defect() -> None:
    """Each mutant runs in the main model's environment: only MUTANT, MUTANT_AT and INVARIANT differ."""
    base = _body(_cfg("model"), ("MUTANT", "INVARIANT"))
    for m in MUTANTS:
        assert _body(_cfg(f"mutant_{m}"), ("MUTANT", "INVARIANT")) == base, m


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    assert re.search(rf"Invariant {MUTANTS[mutant]} is violated", out), out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_entry_mutant_needs_a_limit(tmp_path: Path) -> None:
    """Decision 9: the skipped arm bit bites only once a limit exists, so NoBuy rests on the arm bit too.
    The counterexample must pass through ToggleLimit before the redeploy buy is signed."""
    out = tlc("mutant_entry_skips_arm_bit", tmp_path)
    trace = out[out.index("Invariant NoBuy is violated"):]
    assert "<ToggleLimit" in trace and 'who |-> "redeploy"' in trace and "limit = TRUE" in trace, trace[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Regression (CI regression): plant wipes $HOME, so the jar must be found at the
    toolchain cache beside the lane's PATH java ($LANE_ROOT/bin/java, $LANE_ROOT/tla2tools.jar)."""
    lane = tmp_path / "m0_lane_root"
    (lane / "bin").mkdir(parents=True)
    real_java = shutil.which("java") or "/usr/bin/java"
    (lane / "bin" / "java").symlink_to(real_java)
    (lane / "tla2tools.jar").write_bytes(b"placeholder")
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", f"{lane / 'bin'}:{os.environ.get('PATH', '')}")
    if (FV / "tla2tools.jar").is_file():
        pytest.fail("a jar inside the fv dir would mask the lane lookup")
    assert _jar() == lane / "tla2tools.jar"


def test_missing_java_fails_not_skips(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda _name: None)
    with pytest.raises(pytest.fail.Exception):
        _java()
