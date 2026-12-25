"""
Unified fail-closed KILL sentinel gate.

Recognized sentinel artifacts under each configured root (any present = disarm):
- <root>/KILL
- <root>/KILL.lock

Symlink policy: not followed. Presence uses ``os.path.lexists`` so a dangling
symlink counts as present. Any missing, unsearchable, non-directory, or
unresolvable configured root, or any ``OSError`` during checks, fails closed and
returns ``True`` (kill-present).

Roots checked:
- ``KIT_ROOT`` (resolved via ``tools/paths.py``, never optional).
- Any colon-separated absolute paths listed in ``KILL_GATE_LEGACY_ROOTS``
  (empty by default). A non-absolute or tilde-containing entry fails closed.
  A configured legacy root counts for nothing only when it is also explicitly
  listed in ``BRAE_SAFETY_KILL_OPTIONAL_ROOTS`` and does not exist (not even as a
  dangling symlink).
"""
from __future__ import annotations

import logging
import os
from pathlib import Path

_KILL_ARTIFACTS = ("KILL", "KILL.lock")
_LEGACY_ROOTS_ENV = "KILL_GATE_LEGACY_ROOTS"
_OPTIONAL_ROOTS_ENV = "BRAE_SAFETY_KILL_OPTIONAL_ROOTS"
_LOG = logging.getLogger("kill_gate")


def _legacy_bases() -> tuple[Path, ...]:
    """Additional configured KILL roots from KILL_GATE_LEGACY_ROOTS (empty by default).

    Colon-separated absolute paths. Any non-absolute or tilde entry raises
    ValueError so is_kill_present() fails closed.
    """
    raw = os.environ.get(_LEGACY_ROOTS_ENV, "")
    out: list[Path] = []
    for part in raw.split(":"):
        part = part.strip()
        if not part:
            continue
        if not part.startswith("/") or "~" in part:
            raise ValueError(f"non-absolute legacy root {part!r}")
        out.append(Path(part))
    return tuple(out)


def _kit_root() -> Path:
    import paths

    return Path(paths.KIT_ROOT)


def _sentinel_exists(path: Path) -> bool:
    """lexists so a dangling symlink still counts. Tests monkeypatch this."""
    return os.path.lexists(str(path))


def _base_has_sentinel(base: Path) -> bool:
    for name in _KILL_ARTIFACTS:
        path = base / name
        try:
            if _sentinel_exists(path):
                return True
        except OSError as exc:
            _LOG.critical(
                "kill_gate: lexists OSError on %s (%s) -> kill-present", path, exc
            )
            return True
    return False


def _unsearchable(base: Path) -> bool:
    """An existing but unsearchable KILL base reads PRESENT.

    A missing directory is not unsearchable. lexists swallows EACCES, so a
    mode-000 directory must not be treated as a clean absent scan.
    """
    try:
        if not base.exists():
            return False
        if not os.access(base, os.X_OK):
            return True
        os.listdir(base)
    except FileNotFoundError:
        return False
    except OSError as exc:
        _LOG.critical("kill_gate: unsearchable %s (%s) -> kill-present", base, exc)
        return True
    return False


def _optional_legacy() -> frozenset[Path]:
    """Legacy roots this host explicitly declares optional when absent.

    Colon-separated absolute paths. Anything else in the value is ignored (the
    root stays required). KIT_ROOT can never be made optional.
    """
    out: set[Path] = set()
    for part in os.environ.get(_OPTIONAL_ROOTS_ENV, "").split(":"):
        part = part.strip()
        if not part:
            continue
        if not part.startswith("/") or "~" in part:
            _LOG.critical("kill_gate: ignored non-absolute optional root %r", part)
            continue
        out.add(Path(part))
    return frozenset(out)


def is_kill_present() -> bool:
    """Return True if any recognized KILL artifact exists or any root fails closed.

    Every configured root (``KIT_ROOT`` plus any paths in
    ``KILL_GATE_LEGACY_ROOTS``) fails CLOSED when it cannot be resolved, is
    missing, is not a directory, or is unsearchable. A legacy root counts for
    nothing only when it is listed in ``BRAE_SAFETY_KILL_OPTIONAL_ROOTS`` and is
    missing. A sentinel under any checked base, including a dangling symlink or
    a monkeypatched ``_sentinel_exists`` hit, reads present. This function never
    creates or removes any file.
    """
    try:
        kit_root = _kit_root()
    except Exception as exc:  # incl. ImportError / ValueError from paths
        _LOG.critical("kill_gate: KIT_ROOT resolve failed (%s) -> kill-present", exc)
        return True
    try:
        if not kit_root.is_dir():
            _LOG.critical(
                "kill_gate: KIT_ROOT is not a directory (%s) -> kill-present",
                kit_root,
            )
            return True
    except OSError as exc:
        _LOG.critical("kill_gate: KIT_ROOT stat OSError (%s) -> kill-present", exc)
        return True
    if _unsearchable(kit_root):
        return True
    if _base_has_sentinel(kit_root):
        return True
    try:
        legacies = _legacy_bases()
        optional = _optional_legacy()
    except Exception as exc:
        _LOG.critical("kill_gate: legacy root resolve failed (%s) -> kill-present", exc)
        return True
    for legacy in legacies:
        if _unsearchable(legacy):
            return True
        try:
            is_dir = legacy.is_dir()
        except OSError as exc:
            _LOG.critical("kill_gate: legacy stat OSError %s (%s) -> kill-present", legacy, exc)
            return True
        if not is_dir:
            try:
                legacy_lexists = os.path.lexists(str(legacy))
            except OSError as exc:
                _LOG.critical("kill_gate: legacy lexists OSError %s (%s) -> kill-present", legacy, exc)
                return True
            if legacy in optional and not legacy_lexists:
                continue
            _LOG.critical(
                "kill_gate: configured KILL root missing/not-a-dir %s -> kill-present", legacy
            )
            return True
        if _base_has_sentinel(legacy):
            return True
    return False
