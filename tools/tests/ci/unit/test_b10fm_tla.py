"""Conservation model (BookConservation.tla), checked by TLC.

  * the main model passes (Partition, Conserved, ClaimsInsideCash, UnreadIsUnknown,
    TwoChainsTwoAssets, TypeOK, and the TradeNeutral action property);
  * each of the five mutants fails with each named invariant
    (claims_added_to_cash and keyed_by_symbol name two, so they have two cfgs);
  * each of the two witnesses is violated (the condition is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar
(v1.7.4, sha256 below). Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar,
$HOME/tla2tools.jar, then the toolchain cache <dir of PATH java>/../tla2tools.jar.
Workers (_fv.tlc_workers): passing cfgs use TLC_WORKERS or the available CPUs; mutants and witnesses use one.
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
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

FV = TOOLS / "book_conservation_fv"
SPEC = "BookConservation"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# cfg suffix -> (MUTANT, invariant TLC must report violated). Plan 5.7 mutant table.
MUTANTS = {
    "claims_added_to_cash": ("claims_added_to_cash", "ClaimsInsideCash"),
    "claims_added_to_cash_conserved": ("claims_added_to_cash", "Conserved"),
    "keyed_by_symbol": ("keyed_by_symbol", "TwoChainsTwoAssets"),
    "keyed_by_symbol_partition": ("keyed_by_symbol", "Partition"),
    "unread_as_zero": ("unread_as_zero", "UnreadIsUnknown"),
    "drop_unassigned": ("drop_unassigned", "Conserved"),
    "native_dropped": ("native_dropped", "Conserved"),
}
PLAN_MUTANTS = {
    "claims_added_to_cash": {"ClaimsInsideCash", "Conserved"},
    "keyed_by_symbol": {"TwoChainsTwoAssets", "Partition"},
    "unread_as_zero": {"UnreadIsUnknown"},
    "drop_unassigned": {"Conserved"},
    "native_dropped": {"Conserved"},
}
WITNESSES = {
    "trim_redeploy": "W_trim_redeploy",
    "unassigned_conserves": "W_unassigned_conserves",
}
PASSING = ["main"]
MAIN_INVARIANTS = {"TypeOK", "Partition", "Conserved", "ClaimsInsideCash", "UnreadIsUnknown", "TwoChainsTwoAssets"}


def _lane_cache() -> Path | None:
    """The toolchain jar cache, found beside the PATH java without resolving the symlink
    (same rule as model test_b5_tla.py). The sha256 pin still decides acceptance."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " the bundle 10 model cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the bundle 10 model cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused; passing cfgs
    # at _fv.pass_workers() (TLC_WORKERS overrides), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"{SPEC}_{cfg}.cfg", f"{SPEC}.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B10FM_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def violated(out: str, inv: str) -> bool:
    """TLC reports "Invariant X is violated." after a step, or "... is violated by the initial state:"."""
    return re.search(rf"Invariant {inv} is violated(\.| by the initial state:)", out) is not None


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob(f"{SPEC}_*.cfg")}
    want = {f"{SPEC}_{c}.cfg" for c in PASSING}
    want |= {f"{SPEC}_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"{SPEC}_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for name, (mutant, inv) in MUTANTS.items():
        text = (FV / f"{SPEC}_mutant_{name}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{mutant}"' in text and re.search(rf"^INVARIANT {inv}$", text, re.M), name
    for name, inv in WITNESSES.items():
        text = (FV / f"{SPEC}_witness_{name}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and re.search(rf"^INVARIANT {inv}$", text, re.M), name
    main = (FV / f"{SPEC}_main.cfg").read_text(encoding="utf-8")
    assert 'MUTANT = "none"' in main and "PROPERTY TradeNeutral" in main
    line = re.search(r"^INVARIANT (.*)$", main, re.M)
    assert line and set(line.group(1).split()) == MAIN_INVARIANTS


def test_mutant_table_is_the_plans() -> None:
    """Every (mutant, invariant) pair in plan 5.7 has its own cfg, and nothing else."""
    pairs: dict[str, set[str]] = {}
    for mutant, inv in MUTANTS.values():
        pairs.setdefault(mutant, set()).add(inv)
    assert pairs == PLAN_MUTANTS
    spec = (FV / f"{SPEC}.tla").read_text(encoding="utf-8")
    for mutant in PLAN_MUTANTS:
        assert f'"{mutant}"' in spec


# Canonical six accounting sleeve names verified by the conservation model.
EXPECTED_SLEEVES = frozenset({
    "ANCHORS",
    "AGENT_CORE",
    "FRONTIER",
    "CASH",
    "OPERATING",
    "UNASSIGNED",
})


def test_model_buckets_are_the_code_buckets() -> None:
    """The model's six buckets match the canonical sleeve set."""
    spec = (FV / f"{SPEC}.tla").read_text(encoding="utf-8")
    found = re.search(r"^Buckets == \{(.*)\}$", spec, re.M)
    assert found
    assert {b.strip().strip('"') for b in found.group(1).split(",")} == EXPECTED_SLEEVES


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    assert violated(out, MUTANTS[mutant][1]), out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert violated(out, WITNESSES[witness]), out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The suite a fresh $HOME, so the jar must be found at the toolchain cache beside the
    lane's PATH java ($LANE_ROOT/bin/java, $LANE_ROOT/tla2tools.jar)."""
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
