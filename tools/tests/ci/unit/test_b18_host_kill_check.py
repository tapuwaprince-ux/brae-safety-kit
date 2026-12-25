"""CLI conformance tests for ``tools/kill_check.py``.

Verifies that ``kill_check.py`` exits by the gate's verdict for every sentinel
and root (KIT_ROOT plus two legacy roots configured via
KILL_GATE_LEGACY_ROOTS), plus all fail-closed and error cases, while printing
nothing and never touching the filesystem.
"""
from __future__ import annotations

import ast
import os
import subprocess
import sys
from pathlib import Path

import pytest

TOOLS = Path(__file__).resolve().parents[3]
REPO_ROOT = TOOLS.parent
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import kill_check  # noqa: E402
import kill_gate  # noqa: E402
import paths  # noqa: E402,F401  (kept in sys.modules so monkeypatch restores it)

SENTINELS = ("KILL", "KILL.lock")  # kill_gate docstring: recognized artifacts
ROOTS = ("primary", "legacy_a", "legacy_b")


class Tree:
    def __init__(self, base: Path):
        self.home = base / "home"
        self.primary = base / "engine_root"
        self.legacy_a = self.home / "legacy_root_a"
        self.legacy_b = self.home / "legacy_root_b"
        for d in (self.home, self.primary, self.legacy_a, self.legacy_b):
            d.mkdir(parents=True)
        self.root_env: str | None = str(self.primary)
        self.legacy_env: str | None = f"{self.legacy_a}:{self.legacy_b}"
        self.optional: str | None = None
        self.present: set[str] = set()
        self.raise_on: set[str] = set()

    def root(self, key: str) -> Path:
        return getattr(self, key)


def _apply(tree: Tree, monkeypatch) -> None:
    monkeypatch.setenv("HOME", str(tree.home))
    if tree.root_env is None:
        monkeypatch.delenv("BRAE_SAFETY_KIT_ROOT", raising=False)
    else:
        monkeypatch.setenv("BRAE_SAFETY_KIT_ROOT", tree.root_env)
    if tree.legacy_env is None:
        monkeypatch.delenv("KILL_GATE_LEGACY_ROOTS", raising=False)
    else:
        monkeypatch.setenv("KILL_GATE_LEGACY_ROOTS", tree.legacy_env)
    if tree.optional is None:
        monkeypatch.delenv("BRAE_SAFETY_KILL_OPTIONAL_ROOTS", raising=False)
    else:
        monkeypatch.setenv("BRAE_SAFETY_KILL_OPTIONAL_ROOTS", tree.optional)

    def fake_exists(path: Path) -> bool:
        text = str(path)
        if text in tree.raise_on:
            raise OSError("planted lexists failure")
        return text in tree.present

    monkeypatch.setattr(kill_gate, "_sentinel_exists", fake_exists)
    # Re-resolve paths.KIT_ROOT under this env on the next `import paths`.
    monkeypatch.delitem(sys.modules, "paths", raising=False)


def _gate(tree: Tree, monkeypatch) -> bool:
    _apply(tree, monkeypatch)
    verdict = kill_gate.is_kill_present()
    monkeypatch.delitem(sys.modules, "paths", raising=False)
    return verdict


def _check(tree: Tree, monkeypatch, capsys) -> int:
    _apply(tree, monkeypatch)
    rc = kill_check.main([])
    monkeypatch.delitem(sys.modules, "paths", raising=False)
    out = capsys.readouterr()
    assert out.out == "" and out.err == "", "kill_check must print nothing"
    return rc


# ------------------------------------------------------------ the cases
# Each returns the typed expected verdict (True = KILL present / fail closed).

def _clean(t: Tree):
    return False


def _sentinel_case(root: str, name: str):
    def plant(t: Tree):
        t.present.add(str(t.root(root) / name))
        return True

    plant.__name__ = f"sentinel_{name}_under_{root}"
    return plant


def _lexists_oserror_case(root: str):
    def plant(t: Tree):
        t.raise_on.add(str(t.root(root) / "KILL"))
        return True

    plant.__name__ = f"lexists_oserror_under_{root}"
    return plant


def _primary_missing(t: Tree):
    t.primary.rmdir()
    return True


def _primary_is_file(t: Tree):
    t.primary.rmdir()
    t.primary.write_bytes(b"")
    return True


def _primary_relative(t: Tree):
    t.root_env = "relative/engine_root"
    return True


def _primary_default_is_repo_root(t: Tree):
    t.root_env = None  # paths default: repository root (never a home directory)
    return False


def _primary_default_with_kill(t: Tree):
    t.root_env = None
    t.present.add(str(REPO_ROOT / "KILL.lock"))
    return True


def _legacy_a_missing_required(t: Tree):
    t.legacy_a.rmdir()
    return True


def _legacy_b_missing_required(t: Tree):
    t.legacy_b.rmdir()
    return True


def _legacy_a_missing_optional(t: Tree):
    t.legacy_a.rmdir()
    t.optional = str(t.legacy_a)
    return False


def _both_missing_optional(t: Tree):
    t.legacy_a.rmdir()
    t.legacy_b.rmdir()
    t.optional = f"{t.legacy_a}:{t.legacy_b}"
    return False


def _optional_but_a_file(t: Tree):
    t.legacy_a.rmdir()
    t.legacy_a.write_bytes(b"")
    t.optional = str(t.legacy_a)
    return True


def _optional_dangling_symlink(t: Tree):
    t.legacy_a.rmdir()
    t.legacy_a.symlink_to(t.home / "nowhere")
    t.optional = str(t.legacy_a)
    return True


def _optional_present_with_kill(t: Tree):
    t.optional = str(t.legacy_a)
    t.present.add(str(t.legacy_a / "KILL"))
    return True


def _optional_relative_ignored(t: Tree):
    t.legacy_a.rmdir()
    t.optional = "home/legacy_root_a"
    return True


def _optional_tilde_ignored(t: Tree):
    t.legacy_a.rmdir()
    t.optional = "~/legacy_root_a"
    return True


def _optional_cannot_cover_primary(t: Tree):
    t.primary.rmdir()
    t.optional = str(t.primary)
    return True


def _legacy_not_a_dir(t: Tree):
    t.legacy_b.rmdir()
    t.legacy_b.write_bytes(b"")
    return True


def _legacy_env_relative_fails_closed(t: Tree):
    t.legacy_env = "relative/legacy"
    return True


def _legacy_env_empty_default_clean(t: Tree):
    t.legacy_env = None
    t.legacy_a.rmdir()
    t.legacy_b.rmdir()
    return False


CASES = [_clean]
CASES += [_sentinel_case(root, name) for root in ROOTS for name in SENTINELS]
CASES += [_lexists_oserror_case(root) for root in ROOTS]
CASES += [
    _primary_missing,
    _primary_is_file,
    _primary_relative,
    _primary_default_is_repo_root,
    _primary_default_with_kill,
    _legacy_a_missing_required,
    _legacy_b_missing_required,
    _legacy_a_missing_optional,
    _both_missing_optional,
    _optional_but_a_file,
    _optional_dangling_symlink,
    _optional_present_with_kill,
    _optional_relative_ignored,
    _optional_tilde_ignored,
    _optional_cannot_cover_primary,
    _legacy_not_a_dir,
    _legacy_env_relative_fails_closed,
    _legacy_env_empty_default_clean,
]


@pytest.mark.parametrize("plant", CASES, ids=[c.__name__.lstrip("_") for c in CASES])
def test_exit_equals_gate_verdict(plant, tmp_path, monkeypatch, capsys) -> None:
    tree = Tree(tmp_path)
    expected = plant(tree)
    gate = _gate(tree, monkeypatch)
    rc = _check(tree, monkeypatch, capsys)
    assert gate is expected, "gate disagrees with its docstring rule"
    assert rc == (1 if gate else 0)


def test_matrix_covers_every_sentinel_and_root() -> None:
    names = {c.__name__ for c in CASES}
    for root in ROOTS:
        for sentinel in SENTINELS:
            assert f"sentinel_{sentinel}_under_{root}" in names


def test_unsearchable_root_follows_gate(tmp_path, monkeypatch, capsys) -> None:
    """Mode 000 reads PRESENT for a normal user; root can still search. Either way: agree."""
    tree = Tree(tmp_path)
    os.chmod(tree.legacy_b, 0)
    try:
        gate = _gate(tree, monkeypatch)
        rc = _check(tree, monkeypatch, capsys)
    finally:
        os.chmod(tree.legacy_b, 0o755)
    assert rc == (1 if gate else 0)
    if os.geteuid() != 0:
        assert gate is True


def test_gate_raising_exits_two(tmp_path, monkeypatch, capsys) -> None:
    tree = Tree(tmp_path)
    _apply(tree, monkeypatch)

    def boom() -> bool:
        raise RuntimeError("gate failure")

    monkeypatch.setattr(kill_gate, "is_kill_present", boom)
    assert kill_check.main([]) == 2
    assert capsys.readouterr() == ("", "")


def test_gate_non_bool_exits_two(tmp_path, monkeypatch) -> None:
    monkeypatch.setattr(kill_gate, "is_kill_present", lambda: None)
    assert kill_check.main([]) == 2


@pytest.mark.parametrize("argv", [["--clear"], ["--force-absent"], ["anything"]])
def test_any_argument_refuses(argv) -> None:
    assert kill_check.main(argv) == 2


def test_child_process_exit_matches_gate(monkeypatch) -> None:
    """The real command, as a shell reader runs it, with the parent env unchanged."""
    proc = subprocess.run(
        [sys.executable, str(TOOLS / "kill_check.py")],
        env=dict(os.environ),
        capture_output=True,
        timeout=60,
        check=False,
    )
    monkeypatch.delitem(sys.modules, "paths", raising=False)
    gate = kill_gate.is_kill_present()
    assert proc.stdout == b""
    assert proc.stderr == b""
    assert proc.returncode == (1 if gate else 0)


def test_source_never_writes_or_removes() -> None:
    tree = ast.parse((TOOLS / "kill_check.py").read_text(encoding="utf-8"))
    banned = {"unlink", "remove", "rmdir", "write_text", "write_bytes", "touch", "mkdir",
              "makedirs", "rmtree", "rename", "symlink_to", "truncate", "chmod"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            func = node.func
            name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", "")
            assert name not in banned, name
            assert name != "open", "kill_check opens no file"


def test_gate_logger_state_is_restored(tmp_path, monkeypatch, capsys) -> None:
    """kill_check silences the gate only while it runs; an in-process caller keeps its logging."""
    import logging

    logger = logging.getLogger("kill_gate")
    handlers, propagate = list(logger.handlers), logger.propagate
    tree = Tree(tmp_path)
    tree.legacy_b.rmdir()  # fail-closed path: the gate logs CRITICAL
    assert _check(tree, monkeypatch, capsys) == 1
    assert logger.handlers == handlers
    assert logger.propagate is propagate
