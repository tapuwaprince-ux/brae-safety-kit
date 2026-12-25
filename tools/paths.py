"""Minimal root-path resolver for standalone safety components.

Resolves ``KIT_ROOT`` from ``$BRAE_SAFETY_KIT_ROOT`` when set (must be an absolute
path without ``~``, otherwise raises ``ValueError`` so fail-closed callers
refuse). Defaults to this repository's root directory, never a home directory.
"""
from __future__ import annotations

import os
from pathlib import Path

REPO_ROOT: Path = Path(__file__).resolve().parent.parent


def _resolve_root() -> Path:
    raw = os.environ.get("BRAE_SAFETY_KIT_ROOT")
    if raw is None or raw == "":
        return REPO_ROOT
    if not raw.startswith("/") or "~" in raw:
        raise ValueError(f"BRAE_SAFETY_KIT_ROOT must be an absolute path without '~': {raw!r}")
    return Path(raw)


KIT_ROOT: Path = _resolve_root()
DATA_DIR: Path = KIT_ROOT / "data"
