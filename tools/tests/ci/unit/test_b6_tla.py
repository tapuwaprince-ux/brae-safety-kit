"""Model: the TLA+ model of the profit book (formal specification, as
corrected by section 11 C-1, C-3, C-4, C-5), checked by TLC.

  * the model passes in each safety slice (every safety invariant, GetIsPure, ShadowInert);
  * the liveness cfg passes (CreditEventually, ReservationCloses under the stated fairness);
  * each of the 8 mutants fails with its named invariant or property;
  * each witness is violated (the condition is reachable): the 4 of section 4.5 plus one
    non-vacuity witness (a debit booked at its fill next to a SHADOW row).

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar
(tools/tests/ci/toolchain setup: v1.7.4, sha256 below). The jar helpers are copied from
tools/tests/ci/unit/test_b5_tla.py on m0-post-113-collect-rb5 (not imported: that file is not on main).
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
FV = TOOLS / "profit_book_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

SAFETY_INVARIANTS = ["TypeOK", "CreditIffConfirmed", "DebitOnlyConfirmed", "OncePerKey", "ProjectionIsFold",
                     "NoOverspend", "Conserved"]
ACTION_PROPERTIES = ["GetIsPure", "ShadowInert"]
TEMPORAL_PROPERTIES = ["CreditEventually", "ReservationCloses"]

# mutant -> (named invariant or property, how TLC 2.19 reports it)
MUTANTS = {
    "credit_on_submitted": ("CreditIffConfirmed", "invariant"),
    "no_dedupe": ("OncePerKey", "invariant"),
    "projection_first": ("ProjectionIsFold", "invariant"),
    "get_debits": ("GetIsPure", "action"),
    "debit_target": ("Conserved", "invariant"),
    "shadow_credits": ("ShadowInert", "action"),
    "ignore_reservation": ("NoOverspend", "invariant"),
    "no_release": ("ReservationCloses", "temporal"),
}
WITNESSES = {
    "late": "W_late",          # a fill resolved one cycle late, then credited
    "crash": "W_crash",        # crash between append and projection write, then a correct catch_up
    "replay": "W_replay",      # a replayed fact that changes nothing
    "release": "W_release",    # an aborted redeploy that releases
    "debit": "W_debit",        # non-vacuity: a debit at the fill, with a SHADOW row booked
}
SAFETY = ["safety", "safety_shadow", "safety_tokens"]
PASSING = SAFETY + ["live"]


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
                " item 6.2 cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: item 6.2 cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused; passing cfgs
    # at _fv.pass_workers(), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"TrimBook_{cfg}.cfg", "TrimBook.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B6_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def _cfg(name: str) -> str:
    return (FV / f"TrimBook_{name}.cfg").read_text(encoding="utf-8")


def _checked(text: str, keyword: str) -> list[str]:
    names: list[str] = []
    for line in text.splitlines():
        if line.startswith(keyword + " "):
            names += line.split()[1:]
    return names


def _setup(text: str) -> tuple[str, ...]:
    """Everything in a cfg but its comment, the MUTANT line and what it checks."""
    keep = [ln.strip() for ln in text.splitlines()
            if ln.strip() and not ln.startswith("\\*") and not ln.strip().startswith("MUTANT")
            and not ln.startswith(("INVARIANT ", "PROPERTY "))]
    return tuple(keep)


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("TrimBook_*.cfg")}
    want = {f"TrimBook_{c}.cfg" for c in PASSING}
    want |= {f"TrimBook_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"TrimBook_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for c in SAFETY:
        text = _cfg(c)
        assert 'MUTANT = "none"' in text and "SPECIFICATION Spec" in text
        assert sorted(_checked(text, "INVARIANT")) == sorted(SAFETY_INVARIANTS)
        assert sorted(_checked(text, "PROPERTY")) == sorted(ACTION_PROPERTIES)
    live = _cfg("live")
    assert 'MUTANT = "none"' in live and "SPECIFICATION LiveSpec" in live and "SYMMETRY" not in live
    assert sorted(_checked(live, "PROPERTY")) == sorted(TEMPORAL_PROPERTIES)
    for m, (prop, kind) in MUTANTS.items():
        text = _cfg(f"mutant_{m}")
        assert f'MUTANT = "{m}"' in text
        if kind == "invariant":
            assert _checked(text, "INVARIANT") == [prop] and _checked(text, "PROPERTY") == []
        else:   # the named property is the only thing checked, so a TLC violation is that property's
            assert _checked(text, "PROPERTY") == [prop] and _checked(text, "INVARIANT") == []
    for w, inv in WITNESSES.items():
        text = _cfg(f"witness_{w}")
        assert 'MUTANT = "none"' in text and _checked(text, "INVARIANT") == [inv]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_differs_from_a_passing_cfg_only_by_mutant(mutant: str) -> None:
    """Each mutant runs on exactly the constants of a passing cfg that checks its property, so the
    failure is the defect's and not the slice's."""
    prop, _ = MUTANTS[mutant]
    setup = _setup(_cfg(f"mutant_{mutant}"))
    matches = [c for c in PASSING if _setup(_cfg(c)) == setup
               and prop in _checked(_cfg(c), "INVARIANT") + _checked(_cfg(c), "PROPERTY")]
    assert matches, f"mutant {mutant} has no passing twin"


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_runs_on_a_passing_cfg(witness: str) -> None:
    setup = _setup(_cfg(f"witness_{witness}"))
    assert any(_setup(_cfg(c)) == setup for c in SAFETY), f"witness {witness} has no passing twin"


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_property(mutant: str, tmp_path: Path) -> None:
    prop, kind = MUTANTS[mutant]
    out = tlc(f"mutant_{mutant}", tmp_path)
    if kind == "invariant":
        assert f"Invariant {prop} is violated." in out, out[-3000:]
    elif kind == "action":
        assert f"Action property {prop} is violated." in out, out[-3000:]
    else:
        # TLC 2.19 prints no property name for a liveness violation; the cfg checks only `prop`
        # (test_every_cfg_is_present), so this violation is that property's.
        assert "Temporal properties were violated." in out, out[-3000:]
        assert "is violated." not in out, out[-3000:]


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
