"""Kill gate conformance suite with planted roots.

Plants three KILL roots (KIT_ROOT plus two legacy roots configured through
KILL_GATE_LEGACY_ROOTS) as real directories under tmp_path, declares optional
roots through BRAE_SAFETY_KILL_OPTIONAL_ROOTS where needed, and calls
kill_gate.is_kill_present() read-only.

No file or link named KILL or KILL.lock is ever created: sentinel presence is
routed through kill_gate._sentinel_exists to a neutral stand-in entry (regular
file or dangling symlink) while still invoking os.path.lexists on the stand-in.
Every query is recorded, and a clean run must ask about exactly the six sentinel
paths (three roots x two artifacts). Covered:

  * the four-row truth table of tools/kill_gate_fv/KillPresent.tla
    (present = KILL or KILL.lock) under each root;
  * all fail-closed cases (missing / not-a-dir / unsearchable / unresolvable
    root, invalid KILL_GATE_LEGACY_ROOTS, lexists OSError, dangling symlink);
  * the optional-root whitelist and its limits;
  * default empty KILL_GATE_LEGACY_ROOTS behavior (only KIT_ROOT checked).
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

import pytest

TOOLS = Path(__file__).resolve().parents[3]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import kill_gate  # noqa: E402
import paths  # noqa: E402

# KillPresent.tla: ComputeKill(k, l) == k \/ l. Rows: (KILL, KILL.lock, kill_present).
TRUTH_TABLE = [
    (False, False, False),
    (False, True, True),
    (True, False, True),
    (True, True, True),
]
ROOTS = ("primary", "legacy_a", "legacy_b")


class World:
    def __init__(self, tmp: Path, monkeypatch: pytest.MonkeyPatch) -> None:
        self.tmp = tmp
        self.mp = monkeypatch
        self.home = tmp / "home"
        self.primary = tmp / "injected_root"
        self.legacy_a = self.home / "legacy_root_a"
        self.legacy_b = self.home / "legacy_root_b"
        for d in (self.primary, self.legacy_a, self.legacy_b):
            d.mkdir(parents=True)
        monkeypatch.setenv("HOME", str(self.home))
        monkeypatch.setenv("KILL_GATE_LEGACY_ROOTS", f"{self.legacy_a}:{self.legacy_b}")
        monkeypatch.delenv("BRAE_SAFETY_KILL_OPTIONAL_ROOTS", raising=False)
        monkeypatch.setattr(paths, "KIT_ROOT", self.primary)

        self.stand_ins: dict[Path, Path] = {}
        self.asked: list[Path] = []
        real = kill_gate._sentinel_exists

        def hook(path: Path) -> bool:
            path = Path(path)
            self.asked.append(path)
            return real(self.stand_ins.get(path, path))

        monkeypatch.setattr(kill_gate, "_sentinel_exists", hook)

    def plant(self, sentinel: Path, dangling: bool = False) -> Path:
        """Route the gate's query for `sentinel` to a neutral stand-in entry."""
        assert sentinel.name in ("KILL", "KILL.lock")
        stand_in = self.tmp / "stand_ins" / f"standin_{len(self.stand_ins)}"
        stand_in.parent.mkdir(exist_ok=True)
        if dangling:
            os.symlink(self.tmp / "nowhere", stand_in)
        else:
            stand_in.write_text("1", encoding="utf-8")
        self.stand_ins[sentinel] = stand_in
        return stand_in

    def root(self, name: str) -> Path:
        return {"primary": self.primary, "legacy_a": self.legacy_a, "legacy_b": self.legacy_b}[name]

    def optional(self, *roots: Path | str) -> None:
        self.mp.setenv("BRAE_SAFETY_KILL_OPTIONAL_ROOTS", ":".join(str(r) for r in roots))

    def remove(self, path: Path) -> None:
        path.rmdir()

    def files(self) -> set[Path]:
        return {p for p in self.tmp.rglob("*")}


@pytest.fixture
def world(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> World:
    return World(tmp_path, monkeypatch)


def test_artifact_enum_is_kill_and_lock() -> None:
    assert kill_gate._KILL_ARTIFACTS == ("KILL", "KILL.lock")


def test_clean_planted_roots_read_absent(world: World) -> None:
    before = world.files()
    assert kill_gate.is_kill_present() is False
    assert world.files() == before, "the gate wrote something"
    want = {base / name for base in (world.primary, world.legacy_a, world.legacy_b) for name in ("KILL", "KILL.lock")}
    assert set(world.asked) == want, "the gate checked presence outside its test hook or skipped a sentinel"


def test_default_empty_legacy_roots_checks_only_kit_root(world: World) -> None:
    world.mp.delenv("KILL_GATE_LEGACY_ROOTS", raising=False)
    world.remove(world.legacy_a)
    world.remove(world.legacy_b)
    assert kill_gate.is_kill_present() is False
    assert set(world.asked) == {world.primary / "KILL", world.primary / "KILL.lock"}


@pytest.mark.parametrize("bad_legacy", ["relative/path", "~/legacy_root", "/abs/ok:relative/bad"])
def test_invalid_legacy_roots_env_fails_closed(world: World, bad_legacy: str) -> None:
    world.mp.setenv("KILL_GATE_LEGACY_ROOTS", bad_legacy)
    assert kill_gate.is_kill_present() is True


def test_stand_in_is_seen_through_the_real_hook_body(world: World) -> None:
    """The routed query reaches os.path.lexists on the stand-in, so a removed stand-in reads absent again."""
    stand_in = world.plant(world.legacy_a / "KILL")
    assert kill_gate.is_kill_present() is True
    stand_in.unlink()
    assert kill_gate.is_kill_present() is False


@pytest.mark.parametrize("root", ROOTS)
@pytest.mark.parametrize("kill,lock,want", TRUTH_TABLE)
def test_truth_table_under_each_root(world: World, root: str, kill: bool, lock: bool, want: bool) -> None:
    base = world.root(root)
    if kill:
        world.plant(base / "KILL")
    if lock:
        world.plant(base / "KILL.lock")
    before = world.files()
    assert kill_gate.is_kill_present() is want
    assert world.files() == before, "the gate created or removed a file"


@pytest.mark.parametrize("root", ROOTS)
def test_dangling_symlink_sentinel_is_present(world: World, root: str) -> None:
    stand_in = world.plant(world.root(root) / "KILL.lock", dangling=True)
    assert stand_in.is_symlink() and not stand_in.exists()
    assert kill_gate.is_kill_present() is True


# ---------------------------------------------------------------- fail closed

def test_missing_kit_root_fails_closed(world: World) -> None:
    world.remove(world.primary)
    assert kill_gate.is_kill_present() is True


def test_kit_root_not_a_dir_fails_closed(world: World) -> None:
    world.remove(world.primary)
    world.primary.write_text("x", encoding="utf-8")
    assert kill_gate.is_kill_present() is True


def test_kit_root_unresolvable_fails_closed(world: World) -> None:
    world.mp.setitem(sys.modules, "paths", None)  # import paths -> ImportError inside kill_gate._kit_root
    assert kill_gate.is_kill_present() is True


@pytest.mark.parametrize("root", ROOTS)
def test_unsearchable_root_fails_closed(world: World, root: str) -> None:
    """An existing root without search permission reads present."""
    target = world.root(root)
    real_access = os.access
    world.mp.setattr(os, "access", lambda p, mode, *a, **k: False if Path(p) == target else real_access(p, mode, *a, **k))
    assert kill_gate.is_kill_present() is True


def test_sentinel_lexists_oserror_fails_closed(world: World) -> None:
    real = os.path.lexists

    def lexists(p):
        if os.path.basename(str(p)) == "KILL":
            raise OSError("injected EIO")
        return real(p)

    world.mp.setattr(os.path, "lexists", lexists)
    assert kill_gate.is_kill_present() is True


@pytest.mark.parametrize("legacy", ["legacy_a", "legacy_b"])
def test_missing_legacy_root_not_optional_fails_closed(world: World, legacy: str) -> None:
    world.remove(world.root(legacy))
    assert kill_gate.is_kill_present() is True


@pytest.mark.parametrize("legacy", ["legacy_a", "legacy_b"])
def test_legacy_root_not_a_dir_fails_closed(world: World, legacy: str) -> None:
    path = world.root(legacy)
    world.remove(path)
    path.write_text("x", encoding="utf-8")
    assert kill_gate.is_kill_present() is True


# ---------------------------------------------------------------- declared optional roots

@pytest.mark.parametrize("legacy", ["legacy_a", "legacy_b"])
def test_missing_legacy_root_declared_optional_reads_absent(world: World, legacy: str) -> None:
    world.remove(world.root(legacy))
    world.optional(world.root(legacy))
    assert kill_gate.is_kill_present() is False


def test_both_legacy_roots_declared_optional_and_missing_read_absent(world: World) -> None:
    world.remove(world.legacy_a)
    world.remove(world.legacy_b)
    world.optional(world.legacy_a, world.legacy_b)
    assert kill_gate.is_kill_present() is False


@pytest.mark.parametrize("kill,lock,want", TRUTH_TABLE)
def test_truth_table_holds_with_optional_roots_declared(world: World, kill: bool, lock: bool, want: bool) -> None:
    world.remove(world.legacy_b)
    world.optional(world.legacy_b)
    if kill:
        world.plant(world.primary / "KILL")
    if lock:
        world.plant(world.legacy_a / "KILL.lock")
    assert kill_gate.is_kill_present() is want


def test_optional_root_that_exists_still_counts(world: World) -> None:
    world.optional(world.legacy_b)
    world.plant(world.legacy_b / "KILL")
    assert kill_gate.is_kill_present() is True


def test_kit_root_can_never_be_optional(world: World) -> None:
    world.remove(world.primary)
    world.optional(world.primary)
    assert kill_gate.is_kill_present() is True


def test_relative_optional_entry_is_ignored(world: World) -> None:
    world.remove(world.legacy_b)
    world.optional("home/legacy_root_b", "~/legacy_root_b")
    assert kill_gate.is_kill_present() is True


def test_optional_root_that_is_a_file_fails_closed(world: World) -> None:
    world.remove(world.legacy_b)
    world.legacy_b.write_text("x", encoding="utf-8")
    world.optional(world.legacy_b)
    assert kill_gate.is_kill_present() is True


def test_optional_root_that_is_a_dangling_symlink_fails_closed(world: World) -> None:
    world.remove(world.legacy_b)
    os.symlink(world.tmp / "nowhere", world.legacy_b)
    world.optional(world.legacy_b)
    assert kill_gate.is_kill_present() is True


# ---------------------------------------------------------------- through paths' own env resolution (in-process)

def _gate_with_fresh_paths(world: World, root_env: str) -> bool:
    """Drop the cached `paths` module so kill_gate's own `import paths` re-reads BRAE_SAFETY_KIT_ROOT."""
    world.mp.delitem(sys.modules, "paths")
    world.mp.setenv("BRAE_SAFETY_KIT_ROOT", root_env)
    return kill_gate.is_kill_present()


def test_fresh_paths_reads_the_injected_root(world: World) -> None:
    assert _gate_with_fresh_paths(world, str(world.primary)) is False
    assert Path(sys.modules["paths"].KIT_ROOT) == world.primary
    world.plant(world.primary / "KILL.lock")
    assert kill_gate.is_kill_present() is True


def test_fresh_paths_relative_root_fails_closed(world: World) -> None:
    assert _gate_with_fresh_paths(world, "relative/root") is True
    assert "paths" not in sys.modules, "fail-closed must come from paths refusing the relative root at import"
    assert world.asked == [], "no sentinel may be consulted once KIT_ROOT cannot be resolved"
