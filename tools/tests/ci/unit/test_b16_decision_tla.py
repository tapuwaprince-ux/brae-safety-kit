"""Model decision log v2: the TLA+ model (plan 6.8, module), checked by TLC.

  * the main model passes all seven invariants of plan 6.8;
  * each of the six mutants of plan 6.8 fails by its named invariant (rewrite_in_place by both
    of its two, one cfg each);
  * each witness is violated (the behaviour it names is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar v1.7.4.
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
FV = TOOLS / "decision_log_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# plan 6.8, "Mutant | Must violate" (typed from the plan, not read from the cfgs)
MUTANTS = {
    "rewrite_in_place": ("rewrite_in_place", "AppendOnly"),
    "rewrite_in_place_original": ("rewrite_in_place", "AmendKeepsOriginal"),
    "unlock_before_flush": ("unlock_before_flush", "Chained"),
    "projection_before_journal": ("projection_before_journal", "ProjectionIsFold"),
    "capture_raises": ("capture_raises", "CaptureNeverBlocks"),
    "gap_silent": ("gap_silent", "GapIsVisible"),
    "id_from_clock": ("id_from_clock", "IdUnique"),
}
WITNESSES = {
    "crash_repaired": "W_crash_repaired",
    "gap_adopted": "W_gap_adopted",
    "torn_sealed": "W_torn_sealed",
    "amended": "W_amended",
}
INVARIANTS = ["AppendOnly", "Chained", "ProjectionIsFold", "AmendKeepsOriginal", "CaptureNeverBlocks",
              "GapIsVisible", "IdUnique"]


def _lane_cache() -> Path | None:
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
        pytest.fail("java not found: the decision log model cannot be checked")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused (the registry
    # runs these cfgs too); the passing cfg "base" at _fv.pass_workers(), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"DecisionLog_{cfg}.cfg", "DecisionLog.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg == "base" else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B16_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present_and_names_its_invariant() -> None:
    names = {p.name for p in FV.glob("DecisionLog_*.cfg")}
    want = {"DecisionLog_base.cfg"}
    want |= {f"DecisionLog_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"DecisionLog_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    base = (FV / "DecisionLog_base.cfg").read_text(encoding="utf-8")
    assert 'MUTANT = "none"' in base
    for inv in INVARIANTS:
        assert re.search(rf"^\s+{inv}$", base, re.M), inv
    for cfg, (mutant, inv) in MUTANTS.items():
        text = (FV / f"DecisionLog_mutant_{cfg}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{mutant}"' in text and re.search(rf"^INVARIANT {inv}$", text, re.M)
        assert "NProcs = 2" in text  # two writers (unlock_before_flush needs them)
    assert {m for m, _ in MUTANTS.values()} == {"rewrite_in_place", "unlock_before_flush", "projection_before_journal",
                                                "capture_raises", "gap_silent", "id_from_clock"}


def test_model_passes(tmp_path: Path) -> None:
    out = tlc("base", tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("cfg", sorted(MUTANTS))
def test_mutant_fails_by_its_named_invariant(cfg: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{cfg}", tmp_path)
    assert f"Invariant {MUTANTS[cfg][1]} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]
