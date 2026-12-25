"""PolicySurface TLA+ model (tools/policy_fv/), checked by TLC.

  * the passing configs pass (base with a listed writer; shipped with an empty writers list);
  * each of the 7 mutants fails with its named invariant;
  * each of the 3 witnesses is violated (the condition is reachable).

A missing Java or jar FAILS (it never skips). The jar must be the pinned tla2tools.jar
(v1.7.4, sha256 below). All TLC launches go through ``_fv.tlc_completed`` so runs
share the content-addressed session cache, cap JVM heap, and isolate temp files.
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
import _fv  # noqa: E402

TOOLS = Path(__file__).resolve().parents[3]
FV = TOOLS / "policy_fv"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

MUTANTS = {
    "bound_uses_old_value": "WrittenInBounds",
    "clamp_instead_of_refuse": "NoClamp",
    "dial_writes_cells": "DialOnePath",
    "parent_path_grant": "WrittenInBounds",
    "fallback_is_last_column": "FallbackNotMemory",
    "unset_dial_takes_bold": "UnsetIsLeastRisk",
    "writer_list_writable": "WritersRatifyOnly",
}
WITNESSES = {
    "lands": "W_lands",
    "dial_ratified_only": "W_dial_ratified_only",
    "narrow_fallback": "W_narrow_fallback",
}
PASSING = ["base", "shipped"]
CORE_INVARIANTS = (
    "ResolvedInBounds",
    "WrittenInBounds",
    "DialOnePath",
    "NoClamp",
    "RowOrder",
    "SacredUnreachable",
    "UnsetIsLeastRisk",
    "FallbackNotMemory",
    "WritersRatifyOnly",
    "AuditEvery",
)


def _toolchain_cache() -> Path | None:
    """Toolchain jar cache beside the PATH java without resolving symlinks."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (
        os.environ.get("TLA_TOOLS_JAR"),
        os.environ.get("TLA2TOOLS_JAR"),
        FV / "tla2tools.jar",
        Path.home() / "tla2tools.jar",
        _toolchain_cache(),
    )
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail(
        "tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, cache beside PATH java):"
        " the PolicySurface model cannot be accepted"
    )


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the PolicySurface model cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 900) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    done = _fv.tlc_completed(
        FV,
        f"PolicySurface_{cfg}.cfg",
        "PolicySurface.tla",
        java=_java(),
        jar=jar,
        workers=_fv.pass_workers() if cfg in PASSING else 1,
        timeout=timeout,
    )
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"POLICY_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def violated(out: str, inv: str) -> bool:
    """TLC reports 'Invariant X is violated.' or '... violated by the initial state:'."""
    return re.search(rf"^Error: Invariant {inv} is violated( by the initial state)?[.:]", out, re.M) is not None


def test_every_cfg_is_present() -> None:
    names = {p.name for p in FV.glob("PolicySurface_*.cfg")}
    want = {f"PolicySurface_{c}.cfg" for c in PASSING}
    want |= {f"PolicySurface_mutant_{m}.cfg" for m in MUTANTS}
    want |= {f"PolicySurface_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    for m, inv in MUTANTS.items():
        text = (FV / f"PolicySurface_mutant_{m}.cfg").read_text(encoding="utf-8")
        assert f'MUTANT = "{m}"' in text and f"INVARIANT {inv}\n" in text
    for w, inv in WITNESSES.items():
        text = (FV / f"PolicySurface_witness_{w}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text and f"INVARIANT {inv}\n" in text
    for c in PASSING:
        text = (FV / f"PolicySurface_{c}.cfg").read_text(encoding="utf-8")
        assert 'MUTANT = "none"' in text
        assert all(inv in text for inv in CORE_INVARIANTS), c
    spec = (FV / "PolicySurface.tla").read_text(encoding="utf-8")
    for inv in CORE_INVARIANTS + tuple(WITNESSES.values()):
        assert re.search(rf"^{inv} ==", spec, re.M), inv
    for m in MUTANTS:
        assert f'"{m}"' in spec, m


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant", sorted(MUTANTS))
def test_mutant_fails_with_its_named_invariant(mutant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}", tmp_path)
    assert violated(out, MUTANTS[mutant]), out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert violated(out, WITNESSES[witness]), out[-3000:]


def test_jar_is_found_in_the_toolchain_cache_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """When $HOME is empty, the jar is found beside the PATH java ($CACHE/bin/java, $CACHE/tla2tools.jar)."""
    cache = tmp_path / "toolchain_cache"
    (cache / "bin").mkdir(parents=True)
    real_java = shutil.which("java") or "/usr/bin/java"
    (cache / "bin" / "java").symlink_to(real_java)
    (cache / "tla2tools.jar").write_bytes(b"placeholder")
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", f"{cache / 'bin'}:{os.environ.get('PATH', '')}")
    if (FV / "tla2tools.jar").is_file():
        pytest.fail("a jar inside the fv dir would mask the cache lookup")
    assert _jar() == cache / "tla2tools.jar"
