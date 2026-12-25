"""Shared pytest fixtures for standalone brae-safety-kit tests."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
RECEIPTS_DIR = Path(__file__).resolve().parent / "receipts"

for _p in (str(TOOLS_DIR), str(RECEIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)


@pytest.fixture(autouse=True)
def _isolated_root(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Keep tests isolated from any ambient host environment variables."""
    root = tmp_path / "root"
    root.mkdir(exist_ok=True)
    monkeypatch.setenv("BRAE_SAFETY_KIT_ROOT", str(root))
    monkeypatch.delenv("KILL_GATE_LEGACY_ROOTS", raising=False)
    monkeypatch.delenv("BRAE_SAFETY_KILL_OPTIONAL_ROOTS", raising=False)
