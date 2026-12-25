"""Model, plan 10.7: tools/rail_settlement_fv/RailSettlement.tla, checked by TLC.

  * the model passes in both rate profiles (zero ceilings; non-zero ceilings) with every
    invariant: UnitPriceOne, NoDilution, PendingNotBook, ConservedNet, FreshOnly,
    RedeemWithinCash, FeeFromAccrual, SettleOnce, ZeroRateZeroFee;
  * each of the 8 mutants fails by each invariant the plan names for it (one cfg per pair);
  * each of the 4 witnesses is violated (the condition is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar v1.7.4
(sha256 below). Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar,
$HOME/tla2tools.jar, then the toolchain cache <dir of PATH java>/../tla2tools.jar.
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
FV = TOOLS / "rail_settlement_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# Typed from plan 10.7's mutant table.
MUTANTS = {
    "settle_at_stale_book": ["FreshOnly", "NoDilution"],
    "pending_counted_in_book": ["PendingNotBook", "NoDilution"],
    "price_per_rail": ["UnitPriceOne"],
    "round_up_units": ["NoDilution", "ConservedNet"],
    "fee_on_book_mark": ["FeeFromAccrual"],
    "redeem_forces_sale": ["RedeemWithinCash"],
    "double_settle": ["SettleOnce"],
    "accrue_on_unknown": ["FreshOnly"],
}
WITNESSES = {
    "cross": "W_cross",
    "partial": "W_partial",
    "yield": "W_yield",
    "unknown_booked": "W_unknown_booked",
}
INVARIANTS = ["TypeOK", "UnitPriceOne", "NoDilution", "PendingNotBook", "ConservedNet", "FreshOnly",
              "RedeemWithinCash", "FeeFromAccrual", "SettleOnce", "ZeroRateZeroFee"]
PASSING = ["zero", "rates"]
PAIRS = [(m, inv) for m, invs in MUTANTS.items() for inv in invs]


def _lane_cache() -> Path | None:
    """The toolchain jar cache beside the PATH java ($LANE_ROOT/bin/java, $LANE_ROOT/tla2tools.jar),
    without resolving the symlink: the unit step wipes $HOME."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " plan 10.7 cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: plan 10.7 cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused (the registry
    # runs these cfgs too); passing cfgs at _fv.pass_workers(), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"RailSettlement_{cfg}.cfg", "RailSettlement.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B19_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("RailSettlement_*.cfg")}
    want = {f"RailSettlement_{c}.cfg" for c in PASSING}
    want |= {f"RailSettlement_mutant_{m}__{inv}.cfg" for m, inv in PAIRS}
    want |= {f"RailSettlement_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, inv in PAIRS:
        text = (FV / f"RailSettlement_mutant_{m}__{inv}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == [inv]
    for w, inv in WITNESSES.items():
        text = (FV / f"RailSettlement_witness_{w}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == [inv]
    for c in PASSING:
        text = (FV / f"RailSettlement_{c}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == INVARIANTS
    zero = (FV / "RailSettlement_zero.cfg").read_text(encoding="utf-8")
    assert "CeilM = 0" in zero and "CeilY = 0" in zero          # ZeroRateZeroFee is not vacuous there
    assert set(MUTANTS) and len(MUTANTS) == 8


def test_tracked_cfgs_equal_the_generator() -> None:
    import runpy
    rendered = runpy.run_path(str(FV / "gen_cfgs.py"), run_name="b19_gen")["render"]()
    assert sorted(rendered) == sorted(p.name for p in FV.glob("RailSettlement_*.cfg"))
    for name, text in rendered.items():
        assert (FV / name).read_text(encoding="utf-8") == text, name


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant,invariant", PAIRS, ids=[f"{m}-{i}" for m, i in PAIRS])
def test_mutant_fails_by_its_named_invariant(mutant: str, invariant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}__{invariant}", tmp_path)
    assert f"Invariant {invariant} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Regression (toolchain cache): plant wipes $HOME, so the jar must be found at the toolchain cache
    beside the lane's PATH java ($LANE_ROOT/bin/java, $LANE_ROOT/tla2tools.jar)."""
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


def test_missing_jar_fails_and_never_skips(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    home = tmp_path / "home"
    home.mkdir()
    empty = tmp_path / "nobin"
    (empty / "bin").mkdir(parents=True)
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", str(empty / "bin"))
    with pytest.raises(pytest.fail.Exception):
        _jar()


def test_a_jar_with_the_wrong_sha_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    fake = tmp_path / "tla2tools.jar"
    fake.write_bytes(b"not the pinned jar")
    monkeypatch.setenv("TLA_TOOLS_JAR", str(fake))
    with pytest.raises(AssertionError, match="pinned"):
        tlc("zero", tmp_path)
