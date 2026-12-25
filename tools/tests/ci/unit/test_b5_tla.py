"""Model: the TLA+ model (formal specification), checked by TLC, with the phase II
additions of formal specification (suite).

  * the main model passes on both chains (safety, ResolverSilent, Absorbing);
  * the liveness configs pass (every intent eventually terminal, under the stated fairness);
  * each of the 14 mutants fails with its named invariant;
  * each of the 9 witnesses is violated (the condition is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned
tla2tools.jar (tools/tests/ci/toolchain setup: v1.7.4, sha256 below).
Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain cache <dir of PATH java>/../tla2tools.jar (see _lane_cache).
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
FV = TOOLS / "intent_lifecycle_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

MUTANTS = {
    "resend_on_unknown": "OneAttempt",
    "sign_before_arm": "ArmBeforeSign",
    "abort_on_timeout": "NoFalseAbort",
    "status_before_expiry": "NoFalseAbort",
    "single_operator": "NoFalseAbort",
    "failed_unfinalized": "NoFalseAbort",
    "pending_nonce": "NoGap",
    "seal_drops_mark": "NoFalseAbort",
    "no_lock": "OneAttempt",
    "book_on_submitted": "BookOnce",
    "no_accounting": "Accounted",
    # phase II (5.1)
    "no_watch": "NoAbortWhilePending",
    "paper_on_live_offline": "LiveNeverPapers",
    "second_module_copy": "OneAttemptAcrossCopies",
}
WITNESSES = {
    "confirmed": "W_confirmed",
    "dropped": "W_dropped",
    "foreign": "W_foreign",
    "timeout_included": "W_timeout_included",
    "torn": "W_torn",
    "orphan": "W_orphan",
    # phase II (5.1)
    "late_land": "W_late_land",
    "other_release": "W_other_release",
    "live_refuses": "W_live_refuses",
}
PASSING = ["base", "base_approve", "base_storage", "base_chain", "solana", "solana_storage", "solana_chain", "live_base", "live_solana",
           # phase II (5.1): the watch with chain faults, two module copies, a live run with no executor
           "base_watch", "solana_watch", "base_copies", "live_offline"]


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
                " item 5 cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: item 5 cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 1800) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed): an identical run already completed in this
    # session is reused (test_fv_registry runs these cfgs too). Passing cfgs at _fv.pass_workers(),
    # mutants and witnesses at one worker (the named invariant must be the first one found).
    done = _fv.tlc_completed(FV, f"IntentLifecycle_{cfg}.cfg", "IntentLifecycle.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B5_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("IntentLifecycle_*.cfg")}
    want = {f"IntentLifecycle_{c}.cfg" for c in PASSING}
    want |= {f"IntentLifecycle_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"IntentLifecycle_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, inv in MUTANTS.items():
        text = (FV / f"IntentLifecycle_mutant_{m}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text and f"INVARIANT {inv}" in text


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    assert f"Invariant {MUTANTS[mutant]} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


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
