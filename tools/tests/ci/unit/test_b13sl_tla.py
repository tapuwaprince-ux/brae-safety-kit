"""Model TLA+ model, formal specification, checked by TLC.

  * the model passes enforced and in shadow (NoBreach, LimitLast, SellFree,
    UnknownRefusesBuy, DriftIsSum, RefuseNotResize);
  * each of the 7 mutants fails with each invariant the plan names for it
    (multiplier_after_check names two; each is checked on its own; also checks
    band_on_book: the band applied to total book value instead of the sleeve's target);
  * each of the 2 witnesses is violated (the condition is reachable).

Plan file name `test_b13_tla.py`; this lane's prefix makes it `test_b13sl_tla.py`.

A missing Java or jar FAILS (it never skips). The jar must be the pinned
tla2tools.jar v1.7.4 (sha256 below). Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR,
<fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain cache
<dir of PATH java>/../tla2tools.jar.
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
FV = TOOLS / "sleeve_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

MUTANTS = {
    "check_before_sizing": ("NoBreach",),
    "multiplier_after_check": ("LimitLast", "NoBreach"),
    "entry_skips_door": ("NoBreach",),
    "lagging_view_ignores_pending": ("NoBreach",),
    "unknown_view_passes": ("UnknownRefusesBuy",),
    "shrink_at_door": ("RefuseNotResize",),
    "band_on_book": ("NoBreach",),
}
WITNESSES = {
    "second_refused_on_pending": "W_second_refused_on_pending",
    "headroom_capped_passes": "W_headroom_capped_passes",
}
PASSING = ["enforced", "shadow"]
ALL_INVARIANTS = ("NoBreach", "LimitLast", "SellFree", "UnknownRefusesBuy", "DriftIsSum", "RefuseNotResize")


def _lane_cache() -> Path | None:
    """The toolchain jar cache beside the PATH java (model convention; see test_b5_tla.py)."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " the sleeve model cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the sleeve model cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, *, only_invariant: str | None = None, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    cfg_name = f"SleeveLimit_{cfg}.cfg"
    overlay = None
    if only_invariant is not None:
        text = (FV / cfg_name).read_text(encoding="utf-8")
        text = re.sub(r"^INVARIANT .*$", f"INVARIANT {only_invariant}", text, flags=re.M)
        cfg_name = f"SleeveLimit_{cfg}__{only_invariant}.cfg"
        overlay = {cfg_name: text}
    # One launcher for the suite (_fv.tlc_completed, shared): the derived cfg is an overlay (part of
    # the reuse key); identical runs reused; passing cfgs at _fv.pass_workers() (TLC_WORKERS
    # overrides), mutants, derived cfgs and witnesses at one worker.
    passing = cfg in PASSING and overlay is None
    done = _fv.tlc_completed(FV, cfg_name, "SleeveLimit.tla", java=_java(), jar=jar, overlay=overlay,
                             workers=_fv.pass_workers() if passing else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B13_TLC cfg={cfg} inv={only_invariant} rc={done.returncode} stats={stats[-1] if stats else None} "
          f"reused={int(done.reused)}")
    return out


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("SleeveLimit_*.cfg")}
    want = {f"SleeveLimit_{c}.cfg" for c in PASSING}
    want |= {f"SleeveLimit_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"SleeveLimit_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, invs in MUTANTS.items():
        text = (FV / f"SleeveLimit_mutant_{m}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text and f"INVARIANT {' '.join(invs)}\n" in text
    for wname, inv in WITNESSES.items():
        text = (FV / f"SleeveLimit_witness_{wname}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and f"INVARIANT {inv}\n" in text
    for c in PASSING:
        text = (FV / f"SleeveLimit_{c}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and all(i in text for i in ALL_INVARIANTS)
    spec = (FV / "SleeveLimit.tla").read_text(encoding="utf-8")
    for m in MUTANTS:
        assert f'"{m}"' in spec
    for inv in ALL_INVARIANTS + tuple(WITNESSES.values()):
        assert re.search(rf"^{inv} ==", spec, re.M), inv


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant,invariant", [(m, i) for m, invs in sorted(MUTANTS.items()) for i in invs])
def test_mutant_fails_with_its_named_invariant(mutant: str, invariant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path, only_invariant=invariant)
    assert f"Invariant {invariant} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The M0 unit step wipes $HOME, so the jar must be found beside the lane's PATH java."""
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
