"""N6 / P7-C: the GasBudget TLA+ model (formal specification), checked by TLC.

  * safety passes: CapHolds (reserved + spent <= cap), ChainWithinCap, NoUnreservedSign (no refill
    reaches a signer without a reservation), SpendIsFill (conservation), ReleaseOnlyUnpaid;
  * liveness passes: ReservationCloses (every reservation ends in SPEND or RELEASE) under Fairness;
  * each mutant fails with its named invariant or property;
  * the witness is reachable: a refill reaches the signer while buys are off.

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar
(tools/tests/ci/toolchain setup: v1.7.4, sha256 below). Jar helpers copied from
rb5's tools/tests/ci/unit/test_b5_tla.py (not imported). Each run is a few seconds.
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
FV = TOOLS / "gas_budget_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

MUTANTS = {
    "skip_reserve": ("INVARIANT", "NoUnreservedSign"),
    "settle_target": ("INVARIANT", "SpendIsFill"),
    "abort_keeps_reservation": ("PROPERTY", "ReservationCloses"),
}
WITNESSES = {"refill_buys_off": "W_refill_buys_off"}
PASSING = ["safety", "live"]


def _lane_cache() -> Path | None:
    """The toolchain jar cache, beside the PATH java (see rb5 test_b5_tla.py for why)."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " P7-C cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: P7-C cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 600) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared). It gives every run a private
    # java.io.tmpdir (TLC resolves standard modules there, so a shared /tmp written by a concurrent TLC
    # run cannot break the parse), reuses identical runs, runs passing cfgs at _fv.pass_workers() and
    # mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"GasBudget_{cfg}.cfg", "GasBudget.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B7_GAS_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("GasBudget_*.cfg")}
    want = {f"GasBudget_{c}.cfg" for c in PASSING}
    want |= {f"GasBudget_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"GasBudget_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, (kind, name) in MUTANTS.items():
        text = (FV / f"GasBudget_mutant_{m}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text
        checks = [line for line in text.splitlines() if line.startswith(("INVARIANT", "PROPERTY"))]
        assert checks == [f"{kind} {name}"], checks  # the one named check: a failure is attributable
    safety = (FV / "GasBudget_safety.cfg").read_text(encoding="utf-8")
    for inv in ("CapHolds", "ChainWithinCap", "NoUnreservedSign", "SpendIsFill", "ReleaseOnlyUnpaid"):
        assert inv in safety
    assert "PROPERTY ReservationCloses" in (FV / "GasBudget_live.cfg").read_text(encoding="utf-8")


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_check(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    kind, name = MUTANTS[mutant]
    if kind == "INVARIANT":
        assert f"Invariant {name} is violated." in out, out[-3000:]
    else:
        # TLC does not print the property's name for a liveness violation; the cfg checks only
        # this property (test_every_cfg_is_present), so the violation is ReservationCloses.
        assert "Temporal properties were violated." in out, out[-3000:]
        assert "is violated" not in out.replace("Temporal properties were violated", ""), out[-3000:]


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
