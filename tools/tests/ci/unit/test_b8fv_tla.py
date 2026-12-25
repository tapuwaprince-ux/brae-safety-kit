"""Model suite: the transfer model (formal specification), checked by TLC.

  * the model passes on both chains (the ten safety invariants of section 4.8);
  * ReservationCloses (liveness) passes on both chains under the stated fairness;
  * each of the 10 mutants fails with its named invariant (for unknown_releases, which section 4.8
    says must violate two, the committed cfg checks both and a derived cfg checks each one alone);
  * each of the 6 witness cfgs (5 witnesses, the COMMITTED one on each chain) is violated, i.e. reachable.

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar
(tools/tests/ci/toolchain setup: v1.7.4, sha256 below).
Jar lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar, $HOME/tla2tools.jar, then the toolchain cache <dir of PATH java>/../tla2tools.jar (see _lane_cache).
Workers (shared, _fv.tlc_workers): passing cfgs use TLC_WORKERS or the available CPUs; mutants and witnesses use one.
Every cfg finishes in about a minute or less on one worker.

Named test_b8fv_tla.py (the plan says test_b8_tla.py) to keep the packet's file prefix.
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
FV = TOOLS / "transfer_out_fv"
SPEC = "TransferOut"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# section 4.8 mutant table: mutant -> the invariant(s) it must violate
MUTANTS: dict[str, tuple[str, ...]] = {
    "one_call_two_phase": ("TwoActors",),
    "checker_is_agent": ("TwoActors",),
    "resend_on_unknown": ("AtMostOneSend",),
    "rolling_ignored": ("WithinRolling",),
    "unknown_releases": ("WithinRolling", "UnknownHolds"),
    "limit_at_request_only": ("WithinAction",),
    "shrink_not_refuse": ("ExactAmount",),
    "destination_after_send": ("RefuseBeforeChain",),
    "stale_arm": ("ShutMeansShut",),
    "claims_ignored": ("ClaimsRespected",),
}
# section 4.8 witnesses (the full COMMITTED path once per chain)
WITNESSES = {
    "committed_base": "W_committed",
    "committed_solana": "W_committed",
    "tier_down": "W_tier_down",
    "unknown_booked": "W_unknown_booked",
    "consumed": "W_consumed",
    "expiry": "W_expiry",
}
SAFETY = ("TwoActors", "AtMostOneSend", "WithinAction", "WithinRolling", "DestinationSealed", "ExactAmount",
          "ShutMeansShut", "RefuseBeforeChain", "UnknownHolds", "ClaimsRespected")
LIVENESS = ("ReservationCloses",)
PASSING = ["base", "solana", "live_base", "live_solana"]
MULTI = [(m, inv) for m, invs in sorted(MUTANTS.items()) if len(invs) > 1 for inv in invs]


def _lane_cache() -> Path | None:
    """The toolchain jar cache. toolchain setup writes the pinned jar to $LANE_ROOT/tla2tools.jar and
    links $LANE_ROOT/bin/java, which env-i puts first on PATH. The unit step's `lane_setup.sh plant`
    then wipes $HOME, and env-i passes no variable naming LANE_ROOT. So the cache is found beside the
    PATH java, without resolving the symlink. The sha256 pin still decides whether it is acceptable."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " the bundle 8 transfer model cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the bundle 8 transfer model cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, *, cfg_text: str | None = None, timeout: int = 1800) -> str:
    """Run TLC on TransferOut_<cfg>.cfg through _fv.tlc_completed on the tracked fv dir; cfg_text, when given,
    replaces that cfg as an overlay (part of the reuse key)."""
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    name = f"{SPEC}_{cfg}.cfg"
    # One launcher for the suite (_fv.tlc_completed, shared): cfg_text is an overlay (part of the
    # reuse key); identical runs reused; a passing cfg as tracked at _fv.pass_workers() (TLC_WORKERS
    # overrides), everything else at one worker.
    passing = cfg in PASSING and cfg_text is None
    done = _fv.tlc_completed(FV, name, f"{SPEC}.tla", java=_java(), jar=jar,
                             overlay={name: cfg_text} if cfg_text is not None else None,
                             workers=_fv.pass_workers() if passing else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B8FV_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def _reported(out: str) -> list[str]:
    return re.findall(r"^Error: Invariant (\w+) is violated\.$", out, re.M)


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob(f"{SPEC}_*.cfg")}
    want = {f"{SPEC}_{c}.cfg" for c in PASSING}
    want |= {f"{SPEC}_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"{SPEC}_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, invs in MUTANTS.items():
        text = (FV / f"{SPEC}_mutant_{m}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text and f"INVARIANT {' '.join(invs)}\n" in text, m
    for w, inv in WITNESSES.items():
        text = (FV / f"{SPEC}_witness_{w}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and f"INVARIANT {inv}\n" in text, w
    for chain in ("base", "solana"):
        assert f'CHAIN = "{chain}"' in (FV / f"{SPEC}_witness_committed_{chain}.cfg").read_text(encoding="utf-8")
        safety = (FV / f"{SPEC}_{chain}.cfg").read_text(encoding="utf-8")
        assert f'CHAIN = "{chain}"' in safety and 'MUTANT = "none"' in safety
        assert all(re.search(rf"^INVARIANT .*\b{inv}\b", safety, re.M) for inv in SAFETY), chain
        live = (FV / f"{SPEC}_live_{chain}.cfg").read_text(encoding="utf-8")
        assert f'CHAIN = "{chain}"' in live and "SPECIFICATION LiveSpec" in live
        assert "PROPERTY ReservationCloses" in live and "SYMMETRY" not in live


def test_model_defines_every_section_4_8_obligation() -> None:
    """The spec names every invariant, the liveness property, every witness and every mutant of section 4.8."""
    text = (FV / f"{SPEC}.tla").read_text(encoding="utf-8")
    for name in SAFETY + LIVENESS + tuple(sorted(set(WITNESSES.values()))):
        assert re.search(rf"^{name} ==", text, re.M), name
    for m in MUTANTS:
        assert f'"{m}"' in text, m
    assert (FV / "README.md").is_file()


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    reported = _reported(out)
    assert reported and reported[0] in MUTANTS[mutant], out[-3000:]


@pytest.mark.parametrize(("mutant", "invariant"), MULTI)
def test_mutant_violates_each_named_invariant_alone(mutant: str, invariant: str, tmp_path: Path) -> None:
    """A mutant that section 4.8 says must violate two invariants is shown to violate each one."""
    text = (FV / f"{SPEC}_mutant_{mutant}.cfg").read_text(encoding="utf-8")
    derived = re.sub(r"^INVARIANT .*$", f"INVARIANT {invariant}", text, flags=re.M)
    out = tlc(f"mutant_{mutant}", tmp_path, cfg_text=derived)
    assert _reported(out) == [invariant], out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Regression (model, CI regression): plant wipes $HOME, so the jar must be found at the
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


def test_missing_jar_fails_not_skips(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """With no jar anywhere the lookup raises pytest's Failed (never Skipped)."""
    lane = tmp_path / "no_jar_lane"
    (lane / "bin").mkdir(parents=True)
    (lane / "bin" / "java").symlink_to(shutil.which("java") or "/usr/bin/java")
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", f"{lane / 'bin'}:/nonexistent")
    if (FV / "tla2tools.jar").is_file():
        pytest.fail("a jar inside the fv dir would mask the lookup")
    with pytest.raises(pytest.fail.Exception):
        _jar()
