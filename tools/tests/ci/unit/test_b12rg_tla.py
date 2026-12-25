"""Model section 7.7: tools/regime_fv/RegimeGate.tla, checked by TLC.

  * the passing configs hold every invariant (BuyNeedsMeasured, SellNeverNeedsRegime,
    InventedNeverMeasured, TargetHolds, TightenNowLoosenLater, SnapshotNotOlderThanFetch,
    plus TypeOK);
  * each of the six mutants fails with its named invariant (fallback_as_neutral is
    checked against both of its named invariants, one cfg each; also checks
    snapshot_before_fetch for ORDER-1);
  * the witness (two outage cycles, then recovery) is reachable.

A missing Java or jar FAILS (it never skips). The jar must be the pinned
tla2tools.jar v1.7.4 (sha256 below). Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR,
<fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain cache beside the
PATH java. Workers (shared, _fv.tlc_workers): passing cfgs use TLC_WORKERS or the available CPUs; mutants and witnesses use one.

The plan names this file test_b12_tla.py; module uses the suite b12rg.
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
FV = TOOLS / "regime_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# cfg suffix -> (MUTANT constant, the invariant TLC must report violated)
MUTANTS = {
    "fallback_as_neutral": ("fallback_as_neutral", "BuyNeedsMeasured"),
    "fallback_as_neutral_target": ("fallback_as_neutral", "TargetHolds"),
    "cli_path_unmarked": ("cli_path_unmarked", "InventedNeverMeasured"),
    "silent_stale_hit": ("silent_stale_hit", "BuyNeedsMeasured"),
    "sell_waits_for_regime": ("sell_waits_for_regime", "SellNeverNeedsRegime"),
    "loosen_at_once": ("loosen_at_once", "TightenNowLoosenLater"),
    "snapshot_before_fetch": ("snapshot_before_fetch", "SnapshotNotOlderThanFetch"),
}
WITNESSES = {"outage_recovery": "W_outage_recovery"}
PASSING = ["gate", "gate_ttl3", "trend"]
INVARIANTS = ["TypeOK", "BuyNeedsMeasured", "SellNeverNeedsRegime", "InventedNeverMeasured", "TargetHolds",
              "TightenNowLoosenLater", "SnapshotNotOlderThanFetch"]


def _lane_cache() -> Path | None:
    """The toolchain jar cache: $LANE_ROOT/tla2tools.jar beside $LANE_ROOT/bin/java (as model test)."""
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
        pytest.fail("java not found: the RegimeGate model cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused (the -Xmx1g
    # heap is part of the key, so the registry's default-heap runs of these cfgs are not shared);
    # passing cfgs at _fv.pass_workers() (TLC_WORKERS overrides), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"RegimeGate_{cfg}.cfg", "RegimeGate.tla", java=_java(), jar=jar,
                             jvm_args=("-Xmx1g",), workers=_fv.pass_workers() if cfg in PASSING else 1,
                             timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B12RG_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("RegimeGate_*.cfg")}
    want = {f"RegimeGate_{c}.cfg" for c in PASSING}
    want |= {f"RegimeGate_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"RegimeGate_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    assert len({m for m, _ in MUTANTS.values()}) == 6
    for cfg, (mutant, inv) in MUTANTS.items():
        text = (FV / f"RegimeGate_mutant_{cfg}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{mutant}"' in text and f"INVARIANT {inv}\n" in text
        assert text.count("INVARIANT") == 1  # exactly the named invariant is checked
    for w, inv in WITNESSES.items():
        text = (FV / f"RegimeGate_witness_{w}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and f"INVARIANT {inv}\n" in text
    for c in PASSING:
        text = (FV / f"RegimeGate_{c}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and all(f"  {i}\n" in text for i in INVARIANTS)
    spec = (FV / "RegimeGate.tla").read_text(encoding="utf-8")
    for m, _ in MUTANTS.values():
        assert f'MUTANT = "{m}"' in spec  # every mutant is a branch of the one spec


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("cfg", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(cfg: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{cfg}", tmp_path)
    assert f"Invariant {MUTANTS[cfg][1]} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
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
