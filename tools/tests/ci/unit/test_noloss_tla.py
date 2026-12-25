"""Model suite: the no-loss floor model (formal specification, "A model that is missing"),
checked by TLC.

  * NoLoss.cfg passes (NoArmBelowFloor, FeeUnknownRefuses, BasisUnknownRefuses, TightenAtMostOnce,
    NeverLoosened, TypeOK);
  * each mutant fails with its named invariant, and with every other safety invariant also checked the
    named one is still the one reported (the mutant breaks that property and no other first);
  * each witness is violated (the condition is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar v1.7.4.
Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain
cache <dir of PATH java>/../tla2tools.jar. Mirrors rb5's test_b5_tla.py.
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
FV = TOOLS / "noloss_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

SAFETY = ["TypeOK", "NoArmBelowFloor", "FeeUnknownRefuses", "BasisUnknownRefuses", "TightenAtMostOnce",
          "NeverLoosened"]
MUTANTS = {
    "fee_zero": "FeeUnknownRefuses",
    "floor_first": "NoArmBelowFloor",
    "tighten_twice": "TightenAtMostOnce",
    "loosen": "NeverLoosened",
}
WITNESSES = {
    "normal_allow": "W_normal_allow",
    "tighten_then_allow": "W_tighten_then_allow",
    "refetch_fee_refuses": "W_refetch_fee_refuses",
    "panic_skip": "W_panic_skip",
    "net_refuses": "W_net_refuses",
}


def _lane_cache() -> Path | None:
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " the no-loss model cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the no-loss model cannot be accepted")
    return java


def tlc(cfg_name: str, tmp_path: Path, cfg_text: str | None = None, timeout: int = 600) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): cfg_text is an overlay (part of the
    # reuse key); identical runs reused; the tracked passing cfg NoLoss.cfg at _fv.pass_workers(),
    # everything else at one worker (the strict cfgs assert which invariant TLC reports first).
    passing = cfg_name == "NoLoss.cfg" and cfg_text is None
    done = _fv.tlc_completed(FV, cfg_name, "NoLoss.tla", java=_java(), jar=jar,
                             overlay={cfg_name: cfg_text} if cfg_text is not None else None,
                             workers=_fv.pass_workers() if passing else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"NOLOSS_TLC cfg={cfg_name} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("*.cfg")}
    want = {"NoLoss.cfg"}
    want |= {f"NoLoss_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"NoLoss_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    main = (FV / "NoLoss.cfg").read_text(encoding="utf-8")
    assert 'MUTANT = "none"' in main
    assert re.findall(r"^INVARIANT (\w+)$", main, re.M) == SAFETY
    for m, inv in MUTANTS.items():
        text = (FV / f"NoLoss_mutant_{m}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == [inv]
    for w, inv in WITNESSES.items():
        text = (FV / f"NoLoss_witness_{w}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and re.findall(r"^INVARIANT (\w+)$", text, re.M) == [inv]
    assert (FV / "README.md").is_file() and JAR_SHA == _fv.JAR_SHA256


def test_model_passes(tmp_path: Path) -> None:
    out = tlc("NoLoss.cfg", tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"NoLoss_mutant_{mutant}.cfg", tmp_path)
    assert f"Invariant {MUTANTS[mutant]} is violated." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_breaks_only_its_named_invariant_first(mutant: str, tmp_path: Path) -> None:
    """Every safety invariant is checked, the named one listed last. TLC reports the first listed
    invariant a state violates, so a mutant that also broke another property at that state, or earlier,
    would be reported under the other name."""
    main = (FV / "NoLoss.cfg").read_text(encoding="utf-8")
    named = MUTANTS[mutant]
    order = [i for i in SAFETY if i != named] + [named]
    body = main.replace('MUTANT = "none"', f'MUTANT = "{mutant}"')
    body = re.sub(r"(?m)^INVARIANT \w+\n", "", body)
    body = body.replace("CHECK_DEADLOCK FALSE", "".join(f"INVARIANT {i}\n" for i in order) + "CHECK_DEADLOCK FALSE")
    out = tlc("NoLoss_strict.cfg", tmp_path, cfg_text=body)
    reported = re.findall(r"Invariant (\w+) is violated\.", out)
    assert reported == [named], out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"NoLoss_witness_{witness}.cfg", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The unit step wipes $HOME, so the jar must be found beside the lane's PATH java."""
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


def test_missing_jar_fails_not_skips(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    empty = tmp_path / "empty_bin"
    empty.mkdir()
    monkeypatch.setenv("HOME", str(tmp_path))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", str(empty))
    with pytest.raises(pytest.fail.Exception):
        _jar()
    with pytest.raises(pytest.fail.Exception):
        _java()
