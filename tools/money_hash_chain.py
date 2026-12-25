#!/usr/bin/env python3
"""money_hash_chain.py: append-only SHA-256 hash-chained receipt journal and read-only verifier.

Default journal path:
  data/money_journal_chain.jsonl (overridable via $BRAE_SAFETY_JOURNAL_PATH or --path)

Rolling SHA-256 with prev_hash; head-to-tail verify; 64-zero genesis marker.

Writer: ``append_money_record`` (called by importers only). Readers:
``verify_chain`` / ``chain_status`` / ``hash_chain_integrity_attestation`` and
the CLI below.

The writer holds an exclusive cross-process lock (flock on the sidecar
``<journal>.wlock~``, never deleted; a replaced lock file is detected) for the
whole append, fsyncs with a deadline before releasing it, moves a torn last
line (bytes that are provably not a record) to ``<journal>.quarantine~`` and
records the recovery as a normal chained ``JOURNAL_RECOVERY`` record (seq never
restarts, a record that chains is never removed), and refuses with a
``MoneyJournalError`` subclass, never appending, when it cannot do that safely
(broken chain, hard-linked or non-regular journal, network filesystem, missing
journal when prior booked-record evidence exists). Readers take no lock and
create no file. The journal directory must be on a local filesystem (APFS,
ext4, xfs).

CLI (read-only)::

    python3 tools/money_hash_chain.py --verify-only [--path FILE]
    python3 tools/money_hash_chain.py verify        [--path FILE]

Never writes, never creates the journal or its directory, takes no lock (it
reads one byte snapshot, so a live appender is never blocked). Prints one JSON
object whose integrity/entries/head_hash/errors fields match ``chain_status()``.
Exit codes: 0 chain OK; 1 chain FAIL (entry_hash or prev_hash mismatch); 2 usage
error (bare invocation, unknown flag, empty --path); 3 journal missing,
unreadable, empty, or holding a malformed line. A missing journal fails closed
(exit 3).
"""
from __future__ import annotations

import argparse
import base64
import collections
import hashlib
import io
import json
import math
import os
import re
import secrets
import stat as _stat
import sys
import threading
import time
import uuid
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, Iterator, List, Optional, Tuple

try:  # POSIX only (macOS, Linux). Without it the readers still work and the writer refuses.
    import fcntl
except ImportError:  # pragma: no cover
    fcntl = None  # type: ignore[assignment]

REPO = Path(__file__).resolve().parent.parent
DATA = REPO / "data"
DEFAULT_JOURNAL = DATA / "money_journal_chain.jsonl"
GENESIS_PREV = "0" * 64
_LOCK = threading.Lock()

# Verdict faults (stable strings; additive "fault" key on verify results).
FAULT_MISSING = "journal_missing"
FAULT_UNREADABLE = "journal_unreadable"
FAULT_EMPTY = "journal_empty"
FAULT_MALFORMED = "malformed_line"
FAULT_PREV = "prev_hash_mismatch"
FAULT_HASH = "entry_hash_mismatch"
_INTEGRITY_FAULTS = frozenset({FAULT_PREV, FAULT_HASH})

# The one rule for every fault (verifier): did the reader get an answer about the
# journal's content? Bytes were read (and were empty, undecodable, unparseable or
# did not chain), or the filesystem answered definitively that the journal does
# not exist: that is a verdict about the money record -> a CHAIN fault, which the
# observation gates latch. The read itself failed (permissions, I/O error, a
# directory at the path, a bad path value): nothing is known about the chain -> a
# READ fault, which the gates report as an evaluation error and re-check next cycle.
# Every fault is in exactly one set; the CLI's exit code is unchanged by this
# (1 for _INTEGRITY_FAULTS, 3 for everything else that is not OK).
CHAIN_FAULTS = frozenset({FAULT_MISSING, FAULT_EMPTY, FAULT_MALFORMED, FAULT_PREV, FAULT_HASH})
READ_FAULTS = frozenset({FAULT_UNREADABLE})


def is_chain_fault(fault: Any) -> bool:
    """True when ``fault`` is a verdict about the chain's content (see the rule above)."""
    return isinstance(fault, str) and fault in CHAIN_FAULTS

# CLI exit codes.
EXIT_OK = 0
EXIT_CHAIN_FAIL = 1
EXIT_USAGE = 2
EXIT_UNREADABLE = 3

# verify-only reads one snapshot. If it does not end in a newline an append may
# be in flight: re-read a bounded number of times before judging the last line.
# This bounds a read retry only (no lock, no money limit, no gate). PROPOSED
# bound, not ratified. Derivation: one append is a single write() of one
# sub-KB JSON line (append_money_record), which completes in microseconds, so a
# window of at most 0.2 s (5 reads, 4 sleeps of 0.05 s) exceeds it by orders of
# magnitude while keeping an operator check effectively instant. An empty
# snapshot (file just created, first line not yet written) gets the same settle.
# Failing to settle is never a pass: the partial line is judged and the verdict
# is exit 3 (fail closed).
SNAPSHOT_SETTLE_TRIES = 5
SNAPSHOT_SETTLE_SLEEP_S = 0.05
SNAPSHOT_SETTLE_MAX_WAIT_S = (SNAPSHOT_SETTLE_TRIES - 1) * SNAPSHOT_SETTLE_SLEEP_S


def _now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _journal_path() -> Path:
    override = os.environ.get("BRAE_SAFETY_JOURNAL_PATH", "").strip()
    return Path(override) if override else DEFAULT_JOURNAL


def _canonical_payload(payload: Dict[str, Any]) -> str:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), default=str)


def compute_entry_hash(prev_hash: str, payload: Dict[str, Any], *, ts: str, seq: int) -> str:
    material = f"{prev_hash}|{seq}|{ts}|{_canonical_payload(payload)}".encode("utf-8")
    return hashlib.sha256(material).hexdigest()


# =========================================================================== writer
# Cross-process writer lock, fsync deadline, and torn-tail recovery contract.
# The writer contract, in full:
#
# * One exclusive cross-process lock: ``fcntl.flock`` on the sidecar
#   ``<journal>.wlock~`` (never on the journal itself, so lock-free readers can
#   always snapshot it), taken together with the in-process ``_LOCK``, and held
#   across inspect-tail -> recover -> compute -> write -> fsync, genesis
#   included. The sidecar is opened per acquisition (flock belongs to the open
#   file description, so two opens exclude each other even inside one process);
#   ``_LOCK`` is kept so threads queue on a cheap mutex instead of polling.
#   After the flock succeeds the writer checks that its fd is still the
#   directory entry (inode and nlink against lstat of the path); a lock file
#   that was deleted or replaced meanwhile is released and re-acquired within
#   the same bounded wait. The check is repeated immediately before every write
#   (see ``_assert_lock_current``). Only writers take the lock.
# * The journal must have exactly one name (st_nlink == 1): a hard link would be
#   a second name with a second lock (``MoneyJournalHardLinked``).
# * The journal directory must be on a local filesystem; a detected network
#   filesystem is refused (``MoneyJournalNotLocal``). See ``_filesystem_kind``.
# * Bounded wait, then refuse: ``MoneyJournalLockTimeout``. Never append unlocked.
# * Durable: every write is followed by a full fsync (F_FULLFSYNC on macOS)
#   before the lock is released, and each fsync has its own derived deadline
#   (``sync_wait_bound_s``): past it the partial write is rolled back and the
#   append refused (``MoneyJournalSyncTimeout``). A new journal is created whole
#   (genesis + the first record in a temp, fsync, link into place, dir fsync).
# * The bytes after the journal's last newline are judged by one decision
#   table (``_judge_tail``):
#   trailing NUL bytes are crash padding and are set aside first; then
#     - nothing left (padding only), or no complete JSON value at the start
#       (a torn write: a strict prefix of a record never closes its top-level
#       object)                                          -> QUARANTINE
#     - exactly one record whose hash recomputes and that chains onto the last
#       valid record                                     -> KEEP and repair
#     - anything else (a record that does not chain, a tampered record, a
#       foreign JSON value, a carriage return)           -> REFUSE
#   QUARANTINE: the bytes go to ``<journal>.quarantine~`` (fsync) first; then the
#   journal is atomically replaced by its valid prefix plus a normal chained
#   ``JOURNAL_RECOVERY`` record (temp, fsync, rename, dir fsync), so a reader
#   sees the whole old file or the whole new one, never a mix; then the
#   caller's record is appended. KEEP: the record is kept byte for byte, its
#   newline restored (in place, or by the same atomic replace when padding has
#   to go) and the repair recorded the same way. ``seq`` never restarts on a
#   non-empty journal, and a record that chains is never removed.
# * Everything else that is not a clean chain tail is refused
#   (``MoneyJournalBroken``): appending to a broken chain would launder it.
# * A crash at any recovery step is finished by the next append (the quarantine
#   file's ``event`` row without its ``audited`` row); a torn last row of the
#   quarantine file is ignored and the next row is written after a newline.
# * Every refusal is also logged, best effort and size-bounded, to
#   ``<journal>.refusals~`` so a caller that swallows the exception still leaves
#   a trace in daily health. Nothing the writer raises is a bare OSError: every
#   refusal is a ``MoneyJournalError`` subclass.
#
# Readers (verify_chain / verify_settled / chain_status / the CLI /
# writer_events_summary / find_attempt_record) take no lock and create no file.
# See the specification, "Chain integrity".

# Sidecar names, beside the journal. The lock suffix is file_lock.SIDECAR_SUFFIX
# (registry rule file_lock.wlock): it can never make "KILL.lock" or
# ".pipeline.lock", and "*~" is ignored by the repo, so none of the three is
# untracked dirt for the hygiene gate.
LOCK_SUFFIX = ".wlock~"
QUARANTINE_SUFFIX = ".quarantine~"
REFUSALS_SUFFIX = ".refusals~"
QUARANTINE_SCHEMA = "money-journal-quarantine-v1"
REFUSAL_SCHEMA = "money-journal-refusal-v1"
RECOVERY_RECORD_TYPE = "JOURNAL_RECOVERY"
RECOVERY_TORN_TAIL = "TORN_TAIL_QUARANTINED"
RECOVERY_NEWLINE = "MISSING_NEWLINE_REPAIRED"
RECOVERY_UNLOCKED_APPEND = "UNLOCKED_APPEND_QUARANTINED"
TAIL_KEEP = "keep_and_repair"
TAIL_QUARANTINE = "quarantine"
TAIL_REFUSE = "refuse"
# Crash padding: a crash after the file size grew but before the data reached the
# disk leaves zero-filled blocks (delayed allocation on APFS / ext4 / xfs). Only
# NUL is padding: whitespace is already ignored by the reader, and any other byte
# could be data.
CRASH_PADDING = b"\x00"

# Lock-wait bound. PROPOSED, derived, bounded and settable (HARD rule 10: no
# fixed limit). The longest legitimate hold is one recovery (up to four full
# fsyncs plus one quarantine copy); a normal append is one write + one fsync.
#   bound = clamp(WRITERS x RECOVERY_FACTOR x hold x SAFETY, FLOOR, CEILING)
#   hold    = max(LOCK_WAIT_HOLD_SEED_S, the longest of this process's last 64 holds)
#   WRITERS = processes that can append at once: the bridge, model_governance,
#             reconciliation and key management CLIs (suite §A8)
#   SEED    = from measurement on the LIVE Mac's APFS volume with F_FULLFSYNC
#             (shared, 40 appends at nice 19): hold p50 3.8 ms, max 3.9 ms.
#             The seed is 50 ms, about 13x the slowest hold, to cover a loaded
#             machine; this process's own observed holds raise it further.
#   FLOOR / CEILING are bounds on the derived value, not the value (D1):
#   FLOOR   = an fsync stall on a loaded APFS volume reaches seconds; never wait less
#   CEILING = a bridge request thread must not hang longer; a holder past it is stuck
# Override: BRAE_SAFETY_JOURNAL_LOCK_WAIT_S (seconds) or append_money_record(
# lock_wait_s=...); either is clamped to [FLOOR, CEILING]. A non-numeric,
# non-finite or non-positive override is ignored (the derived bound is used).
LOCK_WAIT_ENV = "BRAE_SAFETY_JOURNAL_LOCK_WAIT_S"
LOCK_WAIT_OVERLAPPING_WRITERS = 4
LOCK_WAIT_RECOVERY_FACTOR = 4
LOCK_WAIT_HOLD_SEED_S = 0.05
LOCK_WAIT_SAFETY = 10.0
LOCK_WAIT_FLOOR_S = 5.0
LOCK_WAIT_CEILING_S = 30.0
_LOCK_POLL_FIRST_S = 0.001
_LOCK_POLL_MAX_S = 0.05
_HOLDS: "collections.deque[float]" = collections.deque(maxlen=64)

# fsync deadline (S3). PROPOSED, derived, bounded and settable, like the lock wait:
#   bound = clamp(SAFETY x max(SEED, the slowest of this process's last 64 syncs), FLOOR, CEILING)
#   SEED    = the measured append hold above (one F_FULLFSYNC dominates it): 50 ms
#   SAFETY  = 100: a healthy sync is ~4 ms; 5 s is a stalled disk, not a slow one
#   CEILING = LOCK_WAIT_CEILING_S / LOCK_WAIT_RECOVERY_FACTOR, so a recovery's four
#             syncs fit inside the longest time a waiter will wait
#   FLOOR   = 2 s: shorter would refuse money records on an ordinary busy disk
# Override: BRAE_SAFETY_JOURNAL_SYNC_WAIT_S, clamped the same way. On expiry the
# write is rolled back (ftruncate to the old size) and MoneyJournalSyncTimeout is
# raised; the fsync itself cannot be cancelled and finishes on a helper thread
# with its own duplicate fd.
SYNC_WAIT_ENV = "BRAE_SAFETY_JOURNAL_SYNC_WAIT_S"
SYNC_WAIT_SEED_S = 0.05
SYNC_WAIT_SAFETY = 100.0
SYNC_WAIT_FLOOR_S = 2.0
SYNC_WAIT_CEILING_S = LOCK_WAIT_CEILING_S / LOCK_WAIT_RECOVERY_FACTOR
_SYNCS: "collections.deque[float]" = collections.deque(maxlen=64)

# Refusal-log bound (S2). PROPOSED, derived from the volume: at most 0.1 % of the
# free space at the moment of writing, kept between 64 KiB (~200 rows: enough to
# see a pattern) and 8 MiB (a size a human can still read). Past it one
# REFUSAL_LOG_FULL row is written and later refusals go to stderr only.
REFUSAL_LOG_FREE_FRACTION = 0.001
REFUSAL_LOG_FLOOR_BYTES = 64 * 1024
REFUSAL_LOG_CEILING_BYTES = 8 * 1024 * 1024

_READ_CHUNK = 65536
_O_CLOEXEC = getattr(os, "O_CLOEXEC", 0)
_O_NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
_CTX = threading.local()  # the lock this thread holds: (fd, path), for _assert_lock_current


class MoneyJournalError(RuntimeError):
    """The writer refused. The journal is unchanged, or is still a valid chain."""


class MoneyJournalLockTimeout(MoneyJournalError):
    """Another writer held the journal lock longer than the wait bound."""


class MoneyJournalLockError(MoneyJournalError):
    """The writer lock or a writer sidecar cannot be accessed, or the lock file was replaced under the writer."""


class MoneyJournalBroken(MoneyJournalError, ValueError):
    """The journal is not a valid chain with at most a torn tail; appending would launder it."""


class MoneyJournalMissing(MoneyJournalError):
    """The journal is absent or empty on a host with evidence of booked money: restore from backup."""


class MoneyJournalNotRegularFile(MoneyJournalError):
    """The journal (or a writer sidecar) is a symlink, a directory or another non-regular file."""


class MoneyJournalHardLinked(MoneyJournalNotRegularFile):
    """The journal has more than one name (st_nlink != 1): one name per journal, one lock per journal."""


class MoneyJournalNotLocal(MoneyJournalLockError):
    """The journal directory is on a network filesystem, where flock is not exclusion."""


class MoneyJournalWriteError(MoneyJournalError):
    """An I/O error (for example ENOSPC) while writing; partial bytes were rolled back."""


class MoneyJournalSyncTimeout(MoneyJournalWriteError):
    """An fsync did not finish within its deadline; the write was rolled back."""


def _clamped_setting(raw: Any, derived: float, floor: float, ceiling: float) -> float:
    val: Optional[float] = None
    if raw is not None and str(raw).strip() != "":
        try:
            f = float(raw)
            if math.isfinite(f) and f > 0:
                val = f
        except (TypeError, ValueError):
            val = None
    if val is None:
        val = derived
    return min(max(val, floor), ceiling)


def lock_wait_bound_s(override: Optional[Any] = None) -> float:
    """The writer's lock-wait bound in seconds (see the derivation above). Never raises."""
    raw = override if override is not None else os.environ.get(LOCK_WAIT_ENV, "")
    hold = max([LOCK_WAIT_HOLD_SEED_S, *_HOLDS])
    derived = LOCK_WAIT_OVERLAPPING_WRITERS * LOCK_WAIT_RECOVERY_FACTOR * hold * LOCK_WAIT_SAFETY
    return _clamped_setting(raw, derived, LOCK_WAIT_FLOOR_S, LOCK_WAIT_CEILING_S)


def sync_wait_bound_s() -> float:
    """The deadline for one fsync, in seconds (see the derivation above). Never raises."""
    derived = SYNC_WAIT_SAFETY * max([SYNC_WAIT_SEED_S, *_SYNCS])
    return _clamped_setting(os.environ.get(SYNC_WAIT_ENV, ""), derived, SYNC_WAIT_FLOOR_S, SYNC_WAIT_CEILING_S)


def _sidecar(jpath: Path, suffix: str) -> Path:
    return jpath.with_name(jpath.name + suffix)


def _temp_name(jpath: Path) -> Path:
    return jpath.with_name(f"{jpath.name}.tmp.{os.getpid()}.{secrets.token_hex(4)}")


def _temp_regex(jpath: Path) -> "re.Pattern[str]":
    return re.compile("^" + re.escape(jpath.name) + r"\.tmp\.[1-9][0-9]{0,9}\.[0-9a-f]{8}$")


def _raw_sync(fd: int) -> None:
    """fsync that reaches the disk: F_FULLFSYNC on macOS (no silent fallback), fsync elsewhere."""
    if sys.platform == "darwin":
        if fcntl is None or getattr(fcntl, "F_FULLFSYNC", None) is None:
            raise OSError("F_FULLFSYNC not available on darwin: refusing to fall back")
        fcntl.fcntl(fd, fcntl.F_FULLFSYNC)
        return
    os.fsync(fd)


def _full_sync(fd: int, syncer: Callable[[int], None] = None) -> None:  # type: ignore[assignment]
    """``_raw_sync`` (or ``syncer``) with a deadline (S3). MoneyJournalSyncTimeout past it, OSError on failure.

    The sync runs on a helper thread over a duplicate fd (so closing ``fd`` later
    can never redirect a late sync to another file); the caller waits at most
    ``sync_wait_bound_s()``.
    """
    bound = sync_wait_bound_s()
    dup = os.dup(fd)
    done = threading.Event()
    box: Dict[str, Any] = {}

    def run() -> None:
        t0 = time.monotonic()
        try:
            (syncer or _raw_sync)(dup)
        except BaseException as exc:  # noqa: BLE001  (handed to the caller below)
            box["exc"] = exc
        finally:
            box["took"] = time.monotonic() - t0
            try:
                os.close(dup)
            except OSError:
                pass
            done.set()

    threading.Thread(target=run, name="money-journal-fsync", daemon=True).start()
    if not done.wait(bound):
        raise MoneyJournalSyncTimeout(f"fsync did not finish within {bound:.3f}s (stalled disk?)")
    _SYNCS.append(float(box.get("took", 0.0)))
    exc = box.get("exc")
    if exc is not None:
        raise exc


def _sync_dir(directory: Path) -> None:
    """Directory fsync (a create or rename is durable), with the same deadline as a file sync."""
    fd = os.open(directory, os.O_RDONLY | _O_CLOEXEC)
    try:
        _full_sync(fd, os.fsync)
    finally:
        os.close(fd)


def _write_all(fd: int, data: bytes) -> None:
    view = memoryview(data)
    while view:
        n = os.write(fd, view)
        if n <= 0:
            raise OSError("short write")
        view = view[n:]


# --------------------------------------------------------------------- filesystem


_NETWORK_FS_DARWIN = frozenset({"nfs", "smbfs", "afpfs", "webdav", "cifs", "ftp", "cddafs"})
# Linux statfs f_type magic numbers of network / cluster filesystems.
_NETWORK_FS_LINUX = {
    0x6969: "nfs", 0x517B: "smb", 0xFF534D42: "cifs", 0xFE534D42: "smb2", 0x00C36400: "ceph",
    0x5346414F: "afs", 0x01021997: "9p", 0x0BD00BD0: "lustre", 0x47504653: "gpfs", 0x013111A8: "ibrix",
    0x564C: "ncp", 0x6B414653: "kafs", 0x73757245: "coda", 0x19830326: "fhgfs",
}
_FUSE_MAGIC = 0x65735546  # FUSE: could be sshfs or a local NTFS driver -> "unknown"


def _filesystem_kind(directory: Path) -> Tuple[str, str]:
    """("local" | "network" | "unknown", detail) for the filesystem holding ``directory``. Never raises.

    macOS: statfs(2) f_flags MNT_LOCAL and f_fstypename. Linux: statfs(2) f_type.
    Read through ctypes from libc; anything that cannot be read is "unknown".
    """
    try:
        import ctypes
        import ctypes.util

        libc = ctypes.CDLL(ctypes.util.find_library("c") or None, use_errno=True)
        buf = ctypes.create_string_buffer(4096)
        statfs = libc.statfs
        if sys.platform == "darwin":
            try:  # x86_64 macOS exports the 64-bit-inode layout under this name; arm64 has only statfs
                statfs = libc["statfs$INODE64"]
            except AttributeError:
                pass
        if statfs(os.fsencode(str(directory)), buf) != 0:
            return "unknown", f"statfs errno {ctypes.get_errno()}"
        raw = buf.raw
        if sys.platform == "darwin":
            # struct statfs (64-bit inode): f_flags u32 at offset 64, f_fstypename char[16] at 72.
            flags = int.from_bytes(raw[64:68], sys.byteorder)
            name = raw[72:88].split(b"\x00", 1)[0].decode("ascii", "replace")
            if name in _NETWORK_FS_DARWIN or not (flags & 0x00001000):  # MNT_LOCAL
                return "network", f"{name} (MNT_LOCAL={'set' if flags & 0x1000 else 'clear'})"
            return "local", name
        if sys.platform.startswith("linux"):
            ftype = int.from_bytes(raw[0:8], sys.byteorder) & 0xFFFFFFFF  # __fsword_t f_type, first field
            if ftype in _NETWORK_FS_LINUX:
                return "network", _NETWORK_FS_LINUX[ftype]
            if ftype == _FUSE_MAGIC:
                return "unknown", "fuse"
            return "local", hex(ftype)
        return "unknown", sys.platform
    except Exception as exc:  # noqa: BLE001
        return "unknown", type(exc).__name__


_FS_UNKNOWN_NOTED: set = set()


def _require_local_filesystem(directory: Path) -> None:
    """Refuse a detected network filesystem (S4). Unknown is allowed, once noted on stderr.

    Why unknown is allowed: detection reads statfs through ctypes; macOS and Linux
    (the two platforms Brae runs) are detected (tests prove it), so "unknown" means a
    platform or Python build where the probe itself fails. Refusing there would stop
    every money record on a host whose disk is in fact local; the design contract still
    requires a local directory, and a detected network filesystem is always refused.
    """
    kind, detail = _filesystem_kind(directory)
    if kind == "network":
        raise MoneyJournalNotLocal(
            f"journal directory is on a network filesystem ({detail}); flock is not exclusion there; "
            f"record NOT appended"
        )
    if kind == "unknown":
        key = (str(directory), detail)
        if key not in _FS_UNKNOWN_NOTED:
            _FS_UNKNOWN_NOTED.add(key)
            try:
                print(f"money_hash_chain: filesystem kind unknown for the journal directory ({detail}); "
                      f"proceeding (the journal must be on a local disk)", file=sys.stderr)
            except Exception:  # noqa: BLE001
                pass


# --------------------------------------------------------------------------- lock


def _lock_is_current(fd: int, lpath: Path) -> bool:
    """True when ``fd`` is still the directory entry ``lpath`` (same inode, not unlinked)."""
    try:
        fst = os.fstat(fd)
        lst = os.lstat(lpath)
    except OSError:
        return False
    return fst.st_nlink >= 1 and (fst.st_dev, fst.st_ino) == (lst.st_dev, lst.st_ino) and _stat.S_ISREG(lst.st_mode)


def _assert_lock_current() -> None:
    """Called immediately before every journal / quarantine write and every rename.

    The window left between this check and the write is one fstat/lstat pair and
    one write(2): microseconds. To fork the chain inside it, someone must delete
    the lock file *and* a second writer must take a fresh lock, read the tail and
    write, all within that gap; if that ever happens the result is two records
    with one prev_hash, which every reader reports (prev_hash_mismatch, the gate
    latches chain_fail): visible, never silent.
    """
    ctx = getattr(_CTX, "held", None)
    if ctx is None:
        raise MoneyJournalLockError("writer lock not held; record NOT appended")
    fd, lpath = ctx
    if not _lock_is_current(fd, lpath):
        raise MoneyJournalLockError(
            f"writer lock {lpath.name} was deleted or replaced while held; refusing to write; record NOT appended"
        )


@contextmanager
def _writer_lock(jpath: Path, wait_s: float) -> Iterator[None]:
    """Exclusive writer lock: ``_LOCK`` then flock on ``<journal>.wlock~``, bounded wait.

    After each successful flock the fd must still be the directory entry; if the
    lock file was deleted or replaced, the fd is closed and the lock re-acquired
    on the current file, within the same deadline (M3).
    """
    deadline = time.monotonic() + wait_s
    if not _LOCK.acquire(timeout=max(wait_s, 0.0)):
        raise MoneyJournalLockTimeout(
            f"money journal writer lock not acquired within {wait_s:.3f}s (in-process); record NOT appended"
        )
    try:
        if fcntl is None:
            raise MoneyJournalLockError("fcntl.flock not available on this platform; record NOT appended")
        lpath = _sidecar(jpath, LOCK_SUFFIX)
        fd = -1
        try:
            while True:
                try:
                    fd = os.open(lpath, os.O_RDWR | os.O_CREAT | _O_NOFOLLOW | _O_CLOEXEC, 0o644)
                except OSError as exc:
                    raise MoneyJournalLockError(
                        f"cannot open writer lock {lpath.name}: {type(exc).__name__}: {exc}; record NOT appended"
                    ) from exc
                if not _stat.S_ISREG(os.fstat(fd).st_mode):
                    raise MoneyJournalNotRegularFile(f"writer lock {lpath.name} is not a regular file")
                delay = _LOCK_POLL_FIRST_S
                while True:
                    try:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except BlockingIOError:
                        pass
                    except InterruptedError:
                        continue
                    except OSError as exc:
                        raise MoneyJournalLockError(
                            f"flock on {lpath.name} failed: {type(exc).__name__}: {exc}; record NOT appended"
                        ) from exc
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise MoneyJournalLockTimeout(
                            f"money journal writer lock {lpath.name} held by another writer for more than "
                            f"{wait_s:.3f}s; record NOT appended"
                        )
                    time.sleep(min(delay, remaining))
                    delay = min(delay * 2, _LOCK_POLL_MAX_S)
                if _lock_is_current(fd, lpath):
                    break
                # The lock file was deleted or replaced: our flock guards nothing. Retry on the current file.
                os.close(fd)
                fd = -1
                if time.monotonic() >= deadline:
                    raise MoneyJournalLockError(
                        f"writer lock {lpath.name} keeps being replaced; record NOT appended"
                    )
            t0 = time.monotonic()
            _CTX.held = (fd, lpath)
            try:
                yield
            finally:
                _CTX.held = None
                _HOLDS.append(time.monotonic() - t0)
                try:
                    fcntl.flock(fd, fcntl.LOCK_UN)
                except OSError:
                    pass  # close() below releases it regardless
        finally:
            if fd >= 0:
                os.close(fd)
    finally:
        _LOCK.release()


# ---------------------------------------------------------------------- reading


def _scan_back(fd: int, size: int, want: int) -> Tuple[int, List[Tuple[int, bytes]], bytes]:
    """Read backwards from ``size`` in growing chunks; correct for any line or tail length.

    Returns ``(frag_start, lines, frag)``: ``frag_start`` is the offset just after
    the last ``\\n`` (0 when there is none), ``frag`` the bytes from there to
    ``size``, and ``lines`` the last ``want`` non-blank complete lines before
    ``frag_start`` as ``(offset, bytes)``, oldest first (fewer at the start of file).
    """
    buf = b""
    pos = size
    chunk = _READ_CHUNK
    while True:
        last_nl = buf.rfind(b"\n")
        if last_nl >= 0 or pos == 0:
            if last_nl < 0:
                return 0, [], buf
            frag_start = pos + last_nl + 1
            parts = buf[:last_nl].split(b"\n")
            offs = []
            off = pos
            for p in parts:
                offs.append(off)
                off += len(p) + 1
            start = 0 if pos == 0 else 1  # parts[0] is partial unless we reached the file start
            full = [(offs[i], parts[i]) for i in range(start, len(parts)) if parts[i].strip()]
            if len(full) >= want or pos == 0:
                return frag_start, full[-want:] if want else [], buf[last_nl + 1:]
        step = min(chunk, pos)
        got = os.pread(fd, step, pos - step)
        if len(got) != step:
            raise OSError(f"short read at offset {pos - step}")
        buf = got + buf
        pos -= step
        chunk *= 2


def _parse_record(line: bytes) -> Optional[Dict[str, Any]]:
    """One journal line judged exactly as ``_verify_stream`` judges it, or None.

    A record is a JSON object whose ``entry_hash`` recomputes from its own
    prev_hash / seq / ts / payload (the verifier's coercions included). Returns
    ``{"seq", "prev", "hash", "entry"}``. Never raises.
    """
    try:
        entry = json.loads(line.decode("utf-8").strip())
    except (UnicodeDecodeError, ValueError, RecursionError):
        return None
    if not isinstance(entry, dict):
        return None
    try:
        seq = int(entry.get("seq", -1))
    except (TypeError, ValueError, OverflowError):
        return None
    prev = str(entry.get("prev_hash") or "")
    ts = str(entry.get("ts") or "")
    payload = entry.get("payload") if isinstance(entry.get("payload"), dict) else {}
    claimed = str(entry.get("entry_hash") or "")
    try:
        recomputed = compute_entry_hash(prev, payload, ts=ts, seq=seq)
    except Exception:  # noqa: BLE001
        return None
    if recomputed != claimed:
        return None
    return {"seq": seq, "prev": prev, "hash": claimed, "entry": entry}


def _starts_with_json_value(core: bytes) -> bool:
    """True when ``core`` (UTF-8) begins with a complete JSON value after leading whitespace.

    A torn write of this writer is a strict prefix of one record line; a record's
    top-level object closes only at its last byte, so a strict prefix never
    begins with a complete JSON value. Anything that does is not a torn write.
    """
    try:
        text = core.decode("utf-8")
    except UnicodeDecodeError:
        return False  # records are ASCII (ensure_ascii); undecodable bytes are not a record
    stripped = text.lstrip(" \t\r\n\x0b\x0c")
    if not stripped:
        return False
    try:
        json.JSONDecoder().raw_decode(stripped)
        return True
    except (ValueError, RecursionError):
        return False


def _judge_tail(frag: bytes, expected_prev: str) -> Tuple[str, Optional[Dict[str, Any]], int, str]:
    """The tail decision table (M1/M2 class). Returns ``(outcome, record, padding_len, reason)``.

    ``frag`` is every byte after the journal's last newline (non-empty);
    ``expected_prev`` the hash of the last valid record (GENESIS_PREV if none).

    | after stripping trailing NUL padding            | outcome    |
    |-------------------------------------------------|------------|
    | nothing left (padding only)                     | QUARANTINE |
    | contains a carriage return                      | REFUSE     |
    | no complete JSON value at the start (torn)      | QUARANTINE |
    | exactly one record, hash recomputes, chains     | KEEP       |
    | anything else (record that does not chain,      | REFUSE     |
    |   tampered record, foreign JSON, trailing junk) |            |
    """
    core = frag.rstrip(CRASH_PADDING)
    pad = len(frag) - len(core)
    if not core:
        return TAIL_QUARANTINE, None, pad, "crash padding only"
    if b"\r" in core:
        return TAIL_REFUSE, None, pad, "a carriage return after the last newline (the reader would split there)"
    if not _starts_with_json_value(core):
        return TAIL_QUARANTINE, None, pad, "a torn write (no complete JSON value): provably not a record"
    rec = _parse_record(core)
    if rec is not None and rec["prev"] == expected_prev:
        return TAIL_KEEP, rec, pad, "a complete record that chains, missing only its newline"
    if rec is not None:
        return TAIL_REFUSE, None, pad, "a complete record that does not chain onto the last valid record"
    return TAIL_REFUSE, None, pad, "a complete JSON value that is not the next record (tampered or foreign)"


class _BoundedReader(io.RawIOBase):
    """Raw reader over ``fd`` bytes [0, limit) via pread (the fd offset is untouched)."""

    def __init__(self, fd: int, limit: int) -> None:
        super().__init__()
        self._fd, self._limit, self._pos = fd, limit, 0

    def readable(self) -> bool:
        return True

    def readinto(self, b: Any) -> int:
        n = min(len(b), self._limit - self._pos)
        if n <= 0:
            return 0
        got = os.pread(self._fd, n, self._pos)
        b[: len(got)] = got
        self._pos += len(got)
        return len(got)


def _verify_prefix(fd: int, limit: int, jpath: Path) -> Dict[str, Any]:
    """The reader's own verdict (``_verify_stream``) over journal bytes [0, limit)."""
    stream = io.TextIOWrapper(io.BufferedReader(_BoundedReader(fd, limit)), encoding="utf-8")
    return _verify_stream(stream, jpath)


def _lstat_regular(path: Path, what: str) -> Optional[os.stat_result]:
    """lstat ``path``: None when absent; refuses a symlink, directory or other non-regular file."""
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        return None
    except OSError as exc:
        raise MoneyJournalLockError(f"cannot stat {what} {path.name}: {type(exc).__name__}: {exc}") from exc
    if not _stat.S_ISREG(st.st_mode):
        kind = "a symlink" if _stat.S_ISLNK(st.st_mode) else ("a directory" if _stat.S_ISDIR(st.st_mode) else "not a regular file")
        raise MoneyJournalNotRegularFile(f"{what} {path.name} is {kind}; refusing to write")
    return st


def _require_single_name(st: os.stat_result, jpath: Path) -> None:
    if st.st_nlink != 1:
        raise MoneyJournalHardLinked(
            f"money journal {jpath.name} has {st.st_nlink} names (hard links); one journal must have one name "
            f"and one lock: remove the extra link (never copy a journal by hard link); record NOT appended"
        )


# ---------------------------------------------------------- booked-money evidence


def _system_data_dir() -> Path:
    """Where the system keeps its state: $BRAE_SAFETY_KIT_ROOT/data, else this repo's data/.

    Never resolves a home-directory default from a checkout.
    """
    raw = os.environ.get("BRAE_SAFETY_KIT_ROOT", "").strip()
    if raw.startswith("/") and "~" not in raw:
        return Path(raw) / "data"
    return DATA


def _is_genesis_line(line: bytes) -> bool:
    rec = _parse_record(line)
    return rec is not None and rec["prev"] == GENESIS_PREV


def _first_line(path: Path, limit: int = _READ_CHUNK * 16) -> bytes:
    with open(path, "rb") as fh:
        return fh.readline(limit)


# Evidence search (round 3, fail-closed check): "cannot tell" is evidence. Every candidate
# is classified ABSENT, NEGATIVE (readable and understood: proves no chain),
# POSITIVE (proves a chain existed) or CANNOT_TELL (exists, but could not be listed,
# opened, parsed, or has an unexpected shape). Genesis is allowed only when every
# candidate is ABSENT or NEGATIVE. Nothing here uses a call that swallows errors
# (no os.walk without onerror, no Path.glob / is_file / is_dir).
_EV_ABSENT, _EV_NEGATIVE, _EV_POSITIVE, _EV_CANNOT_TELL = "absent", "negative", "positive", "cannot_tell"
_HEX = frozenset("0123456789abcdef")


def _probe(path: Path) -> Tuple[str, Optional[os.stat_result], str]:
    """("absent" | "file" | "dir" | "other" | "cannot_tell", stat, detail). Never raises.

    A symlink is followed: a dangling one (its target does not exist) is absent; one
    that cannot be resolved for any other reason (permission, loop) cannot tell.
    """
    try:
        st = os.lstat(path)
    except (FileNotFoundError, NotADirectoryError):
        return "absent", None, ""
    except OSError as exc:
        return "cannot_tell", None, f"lstat {type(exc).__name__}"
    if _stat.S_ISLNK(st.st_mode):
        try:
            st = os.stat(path)
        except (FileNotFoundError, NotADirectoryError):
            return "absent", None, "dangling symlink"
        except OSError as exc:
            return "cannot_tell", None, f"symlink {type(exc).__name__}"
    if _stat.S_ISREG(st.st_mode):
        return "file", st, ""
    if _stat.S_ISDIR(st.st_mode):
        return "dir", st, ""
    return "other", st, "not a regular file or directory"


def _read_json_candidate(path: Path) -> Tuple[str, Any, str]:
    """("ok", obj, "") or ("absent" | "cannot_tell", None, detail) for one candidate file."""
    kind, _st, detail = _probe(path)
    if kind == "absent":
        return "absent", None, detail
    if kind != "file":
        return "cannot_tell", None, detail or kind
    try:
        with open(path, "rb") as fh:
            raw = fh.read()
    except (FileNotFoundError, NotADirectoryError):
        return "absent", None, "vanished"
    except OSError as exc:
        return "cannot_tell", None, f"unreadable ({type(exc).__name__})"
    try:
        return "ok", json.loads(raw.decode("utf-8")), ""
    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
        return "cannot_tell", None, f"corrupt ({type(exc).__name__})"


def _judge_ceremony(obj: Any) -> Tuple[str, str]:
    """A ceremony record: positive if its attestation_chain holds a journal entry hash.

    ``create_ceremony`` writes ``attestation_chain: []`` and the routes add an
    entry_hash only after a journal append succeeded, so an empty chain (the current
    request's own ceremony, or one whose journal row was never booked) is understood
    negative. Any other shape cannot tell.
    """
    if not isinstance(obj, dict):
        return _EV_CANNOT_TELL, "ceremony is not a JSON object"
    chain = obj.get("attestation_chain")
    if not isinstance(chain, list):
        return _EV_CANNOT_TELL, "ceremony without an attestation_chain list"
    if not chain:
        return _EV_NEGATIVE, ""
    if all(isinstance(h, str) and len(h) == 64 and set(h) <= _HEX for h in chain):
        return _EV_POSITIVE, "ceremony with a journal attestation"
    return _EV_CANNOT_TELL, "attestation_chain of an unexpected shape"


_LEGACY_HASH_BLOCK_KEYS = frozenset({"pass", "note"})


def _parse_utc_ts(raw: Any) -> Optional[datetime]:
    try:
        dt = datetime.fromisoformat(str(raw).replace("Z", "+00:00"))
    except (TypeError, ValueError):
        return None
    return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)


def _classify_hash_block(day: Any) -> Dict[str, Any]:
    """Classify one parsed daily attestation object. Never raises."""
    try:
        if not isinstance(day, dict):
            return {"kind": "eval_error", "note": "day file is not a JSON object"}
        base: Dict[str, Any] = {"attestation_ts": day.get("attestation_ts"), "date_utc": day.get("date_utc")}
        hc = day.get("hash_chain_integrity")
        if not isinstance(hc, dict):
            return {**base, "kind": "eval_error", "note": "hash_chain_integrity missing or not an object"}
        if "pass" not in hc:
            return {**base, "kind": "eval_error", "note": "hash_chain_integrity.pass missing"}
        passed = hc.get("pass")
        if not isinstance(passed, bool):
            return {**base, "kind": "eval_error",
                    "note": f"hash_chain_integrity.pass not boolean ({type(passed).__name__})"}
        if passed is False:
            fault = hc.get("fault")
            chain = hc.get("error") is None and is_chain_fault(fault)
            if chain:
                return {**base, "kind": "chain_fail", "note": f"attestation chain FAIL fault={fault}"}
            return {**base, "kind": "eval_error",
                    "note": f"attestation could not verify: {hc.get('error') or fault}"}
        if set(hc) <= _LEGACY_HASH_BLOCK_KEYS:
            return {**base, "kind": "legacy_pass",
                    "note": "legacy pass:true without entry_count/head_hash (not evidence)"}
        n = hc.get("entry_count")
        head = hc.get("head_hash")
        if (
            hc.get("ok") is True
            and hc.get("error") is None
            and isinstance(n, int)
            and not isinstance(n, bool)
            and n >= 1
            and isinstance(head, str)
            and len(head) == 64
            and set(head) <= _HEX
            and _parse_utc_ts(day.get("attestation_ts")) is not None
        ):
            prev = hc.get("previous_attested_entry_count")
            return {**base, "kind": "valid_pass", "entry_count": n, "note": f"attestation pass entries={n}",
                    "shorter_than_last_attested": hc.get("shorter_than_last_attested") is True,
                    "previous_attested_entry_count": prev if isinstance(prev, int) and not isinstance(prev, bool) else None}
        return {**base, "kind": "eval_error",
                "note": "pass:true block contradictory or malformed (ok / entry_count / head_hash / attestation_ts)"}
    except Exception as exc:  # noqa: BLE001
        return {"kind": "eval_error", "note": f"classify raised {type(exc).__name__}"}


def _judge_day_file(obj: Any) -> Tuple[str, str]:
    """Classify a daily attestation file using the vendored hash-block classifier.

    valid_pass (a verified chain with entries) -> positive; chain_fail with fault
    journal_missing / journal_empty -> negative (no records existed); any other
    chain_fail (a chain existed but was broken) -> positive; legacy_pass
    ({"pass": true} alone) -> negative; eval_error -> cannot tell.
    """
    c = _classify_hash_block(obj)
    kind = c.get("kind")
    if kind == "valid_pass":
        return _EV_POSITIVE, "attestation of a verified chain"
    if kind == "legacy_pass":
        return _EV_NEGATIVE, ""
    if kind == "chain_fail":
        hc = obj.get("hash_chain_integrity") if isinstance(obj, dict) else None
        fault = hc.get("fault") if isinstance(hc, dict) else None
        if fault in (FAULT_MISSING, FAULT_EMPTY):
            return _EV_NEGATIVE, ""
        return _EV_POSITIVE, f"attestation of a broken chain ({fault})"
    return _EV_CANNOT_TELL, f"day file not understood ({c.get('note')})"


def _ceremony_evidence(cer_root: Path) -> List[str]:
    """Hits under the ceremonies root (dotfiles and ``snapshots`` excluded; *.json are candidates)."""
    hits: List[str] = []
    kind, _st, detail = _probe(cer_root)
    if kind == "absent":
        return hits
    if kind != "dir":
        return [f"ceremonies root cannot tell ({detail or kind})"]
    errors: List[OSError] = []
    for dirpath, dirnames, filenames in os.walk(cer_root, onerror=errors.append):
        keep = []
        for dname in sorted(dirnames):
            if dname.startswith(".") or dname == "snapshots":
                continue
            full = Path(dirpath) / dname
            if os.path.islink(full):  # not followed by os.walk: judge it here
                k, _s, det = _probe(full)
                if k != "absent":
                    hits.append(f"ceremonies: symlinked directory {dname} not followed ({det or k})")
                continue
            keep.append(dname)
        dirnames[:] = keep
        for name in sorted(filenames):
            if name.startswith(".") or not name.endswith(".json"):
                continue
            full = Path(dirpath) / name
            status, obj, det = _read_json_candidate(full)
            if status == "absent":
                continue
            rel = os.path.relpath(full, cer_root)
            if status != "ok":
                hits.append(f"ceremony {rel} cannot tell ({det})")
                continue
            verdict, why = _judge_ceremony(obj)
            if verdict != _EV_NEGATIVE:
                hits.append(f"ceremony {rel}: {why}")
    for exc in errors:  # a directory that could not be listed (root or below)
        where = os.path.relpath(getattr(exc, "filename", "") or str(cer_root), cer_root)
        hits.append(f"ceremonies directory {where} unreadable ({type(exc).__name__})")
    return hits


def _attestation_evidence(att_dir: Path) -> List[str]:
    """Hits among ``day_*.json`` in the attestations directory (dotfiles excluded)."""
    kind, _st, detail = _probe(att_dir)
    if kind == "absent":
        return []
    if kind != "dir":
        return [f"attestations directory cannot tell ({detail or kind})"]
    try:
        names = sorted(os.listdir(att_dir))  # raises, unlike Path.glob
    except (FileNotFoundError, NotADirectoryError):
        return []
    except OSError as exc:
        return [f"attestations directory unreadable ({type(exc).__name__})"]
    hits: List[str] = []
    for name in names:
        if name.startswith(".") or not (name.startswith("day_") and name.endswith(".json")):
            continue
        status, obj, det = _read_json_candidate(att_dir / name)
        if status == "absent":
            continue
        if status != "ok":
            hits.append(f"day file {name} cannot tell ({det})")
            continue
        verdict, why = _judge_day_file(obj)
        if verdict != _EV_NEGATIVE:
            hits.append(f"day file {name}: {why}")
    return hits


def _journal_copy_evidence(path: Path, what: str) -> Optional[str]:
    """A journal-named file: positive if it starts with a valid genesis record, else cannot tell."""
    kind, st, detail = _probe(path)
    if kind == "absent":
        return None
    if kind != "file" or st is None:
        return f"{what} {path.name} cannot tell ({detail or kind})"
    try:
        with open(path, "rb") as fh:
            first = fh.readline(_READ_CHUNK * 16)
    except (FileNotFoundError, NotADirectoryError):
        return None
    except OSError as exc:
        return f"{what} {path.name} unreadable ({type(exc).__name__})"
    if _is_genesis_line(first):
        return f"{what} {path.name} (starts with a genesis record)"
    if not first.strip():
        return None if st.st_size == 0 else f"{what} {path.name} cannot tell (no first record)"
    return f"{what} {path.name} cannot tell (first line is not a genesis record)"


def _booked_money_evidence(jpath: Path, *, include_system_dir: bool) -> List[str]:
    """Things that prove, or might prove, a money journal existed on this host.

    "Cannot tell" is evidence (fail-closed check): an existing directory or candidate file
    that cannot be listed, opened or parsed, or has an unexpected shape, counts as a
    hit and genesis is refused. The line between not-evidence and cannot-tell is
    readability: the round-2 exclusions below are readable and understood.

    Looked for beside the journal and, when the journal path was not passed
    explicitly by the caller, also in the system data directory (S1).
      POSITIVE: a quarantine sidecar of a journal; a journal copy (``<journal>.*``
        sibling, backup, restore copy) or, in the system data dir, the system journal
        itself, whose first line is a valid genesis record; a ceremony whose
        attestation_chain holds a journal entry hash; a day file that attests a
        verified chain, or a broken one.
      NEGATIVE (readable, understood, allows genesis): dotfiles; empty directories;
        a ceremony with an empty attestation_chain (the current request's own); a
        day file whose hash block says the journal is missing or empty; a legacy
        {"pass": true} day file; a zero-byte journal copy; the writer's lock, refusal
        log and temp names; a dangling symlink (its target does not exist).
      CANNOT TELL (a hit): anything else that exists, including an unreadable
        directory at any depth, an unreadable or corrupt candidate file, a file of an
        unexpected shape, a symlink that cannot be resolved.
    """
    parent = jpath.parent  # bound once: Path.parent builds a new object on every access
    dirs = [parent]
    system = _system_data_dir()
    if include_system_dir:
        try:
            if system.resolve() != parent.resolve():
                dirs.append(system)
        except OSError:
            dirs.append(system)
    found: List[str] = []
    own = {jpath.name + LOCK_SUFFIX, jpath.name + REFUSALS_SUFFIX}
    tmp_re = _temp_regex(jpath)
    for d in dirs:
        label = "journal dir" if d is parent else "system data dir"
        kind, _st, detail = _probe(d)
        if kind == "absent":
            continue
        if kind != "dir":
            found.append(f"{label} cannot tell ({detail or kind})")
            continue
        try:
            names = sorted(os.listdir(d))
        except (FileNotFoundError, NotADirectoryError):
            continue
        except OSError as exc:
            found.append(f"{label} unreadable ({type(exc).__name__})")
            continue
        stems = {jpath.name, DEFAULT_JOURNAL.name}
        for n in names:
            if n.startswith("."):
                continue
            for stem in stems:
                hit: Optional[str] = None
                if n == stem + QUARANTINE_SUFFIX:
                    k, _s, det = _probe(d / n)
                    if k != "absent":
                        hit = f"{n} (a quarantine sidecar{': ' + det if det else ''})"
                elif n == stem and d is not parent:
                    hit = _journal_copy_evidence(d / n, "journal")
                elif (n.startswith(stem + ".") and n not in own and not tmp_re.match(n)
                      and not n.endswith((LOCK_SUFFIX, REFUSALS_SUFFIX))):
                    hit = _journal_copy_evidence(d / n, "journal copy")
                if hit:
                    found.append(f"{label}: {hit}")
        state = d / "_state"
        k, _s, det = _probe(state)
        if k == "absent":
            continue
        if k != "dir":
            found.append(f"{label}: _state cannot tell ({det or k})")
            continue
        found.extend(f"{label}: {h}" for h in _ceremony_evidence(state / "write_action_ceremonies"))
        found.extend(f"{label}: {h}" for h in _attestation_evidence(state / "observation_attestations"))
    return sorted(set(found))


def _remove_stale_temps(jpath: Path) -> None:
    """Under the lock only the holder writes temps, so any temp of ours that exists now is stale."""
    tmp_re = _temp_regex(jpath)
    try:
        for e in os.scandir(jpath.parent):
            if tmp_re.match(e.name) and e.is_file(follow_symlinks=False):
                try:
                    os.unlink(e.path)
                except OSError:
                    pass
    except OSError:
        pass


# ---------------------------------------------------------------------- writing


def _entry_line(record_type: str, body: Dict[str, Any], *, seq: int, prev_hash: str, source: str,
                handling_state: str) -> Tuple[Dict[str, Any], bytes]:
    ts = _now_iso()
    entry = {
        "seq": seq,
        "ts": ts,
        "record_type": record_type,
        "prev_hash": prev_hash,
        "entry_hash": compute_entry_hash(prev_hash, body, ts=ts, seq=seq),
        "source": source,
        "payload": body,
        "handling_state": handling_state,
    }
    return entry, (json.dumps(entry, separators=(",", ":"), default=str) + "\n").encode("utf-8")


def _genesis_line(source: str) -> Tuple[Dict[str, Any], bytes]:
    payload = {"marker": "GENESIS", "wave": "WAVE_3_MONEY_RECORD_TRUST"}
    return _entry_line("GENESIS", payload, seq=0, prev_hash=GENESIS_PREV, source=source,
                       handling_state="n/a_synchronous_only")


def _append_bytes(fd: int, data: bytes, what: str, *, expect_size: Optional[int] = None) -> int:
    """Write ``data`` at the end of ``fd`` (O_APPEND) and full-fsync; on failure roll back to the old size.

    Immediately before the write: the lock is still ours (M3) and, when given,
    the file still has ``expect_size`` bytes (nothing was appended since we read it).
    """
    _assert_lock_current()
    pre = os.fstat(fd).st_size
    if expect_size is not None and pre != expect_size:
        raise MoneyJournalBroken(
            f"{what}: the file grew from {expect_size} to {pre} bytes under the writer lock (an unlocked "
            f"writer?); record NOT appended"
        )
    try:
        _write_all(fd, data)
        _full_sync(fd)
    except (OSError, MoneyJournalSyncTimeout) as exc:
        rolled = False
        try:
            os.ftruncate(fd, pre)  # under the lock, so no other writer's bytes can be cut
            rolled = True
        except OSError:
            pass
        if rolled and not isinstance(exc, MoneyJournalSyncTimeout):
            try:
                _full_sync(fd)  # best effort; a stalled disk is not waited on twice
            except Exception:  # noqa: BLE001
                pass
        cls = MoneyJournalSyncTimeout if isinstance(exc, MoneyJournalSyncTimeout) else MoneyJournalWriteError
        raise cls(f"{what}: {type(exc).__name__}: {exc}; rolled back={rolled}; record NOT appended") from exc
    return pre + len(data)  # the size this writer made, never re-read after its own syncs (R-G2)


def _q_state(qpath: Path) -> Dict[str, Any]:
    """The quarantine sidecar, read whole: the events still pending, oldest first.

    Train 3 B25 (R-G3): the sidecar is evidence, not authority. Every complete line
    is read; a line that is not a JSON object with a known ``row`` is skipped and
    counted (a hand edit cannot hide an event by following it). An ``event`` is
    pending until an ``audited`` or ``unverified`` row names its ``event_id``. A torn
    final fragment (a crash while writing it) is ignored and the next row is written
    after a newline (R5). Pending events are completed only with the journal's
    corroboration (``_resolve_pending``), never on the sidecar's word alone.
    """
    st = _lstat_regular(qpath, "quarantine file")
    if st is None:
        return {"exists": False, "pending": [], "seal": False, "malformed": 0}
    try:
        fd = os.open(qpath, os.O_RDONLY | _O_NOFOLLOW | _O_CLOEXEC)
    except OSError as exc:
        raise MoneyJournalLockError(f"cannot read quarantine file {qpath.name}: {type(exc).__name__}: {exc}") from exc
    try:
        chunks = []
        while True:
            got = os.read(fd, 1 << 20)
            if not got:
                break
            chunks.append(got)
    except OSError as exc:
        raise MoneyJournalLockError(f"cannot read quarantine file {qpath.name}: {exc}") from exc
    finally:
        os.close(fd)
    data = b"".join(chunks)
    seal = bool(data) and not data.endswith(b"\n")
    lines = data.split(b"\n")[:-1]  # the last element is "" or the torn fragment
    events: Dict[str, Dict[str, Any]] = {}
    closed = set()
    malformed = 0
    for raw in lines:
        if not raw.strip():
            continue
        try:
            row = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, ValueError, RecursionError):
            malformed += 1
            continue
        if not isinstance(row, dict) or not isinstance(row.get("event_id"), str) or not row.get("event_id"):
            malformed += 1
            continue
        kind = row.get("row")
        if kind == "event":
            events.setdefault(row["event_id"], row)
        elif kind in ("audited", "unverified"):
            closed.add(row["event_id"])
        else:
            malformed += 1
    pending = [ev for eid, ev in events.items() if eid not in closed]
    return {"exists": True, "pending": pending, "seal": seal, "malformed": malformed}


def _q_append(qpath: Path, row: Dict[str, Any], *, seal: bool, mode: int) -> None:
    """Append one row to the quarantine file and full-fsync it (directory too when created)."""
    created = not os.path.lexists(qpath)
    try:
        fd = os.open(qpath, os.O_WRONLY | os.O_APPEND | os.O_CREAT | _O_NOFOLLOW | _O_CLOEXEC, mode)
    except OSError as exc:
        raise MoneyJournalWriteError(
            f"cannot open quarantine file {qpath.name}: {type(exc).__name__}: {exc}; journal unchanged"
        ) from exc
    try:
        if not _stat.S_ISREG(os.fstat(fd).st_mode):
            raise MoneyJournalNotRegularFile(f"quarantine file {qpath.name} is not a regular file")
        data = (b"\n" if seal else b"") + (json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n").encode()
        _append_bytes(fd, data, f"quarantine write {qpath.name}")
    finally:
        os.close(fd)
    if created:
        try:
            _sync_dir(qpath.parent)
        except OSError as exc:
            raise MoneyJournalWriteError(f"directory fsync after creating {qpath.name}: {exc}") from exc


def _refusal_log_bound(directory: Path) -> int:
    try:
        st = os.statvfs(directory)
        free = st.f_bavail * st.f_frsize
    except (OSError, AttributeError):
        free = 0
    return int(min(max(free * REFUSAL_LOG_FREE_FRACTION, REFUSAL_LOG_FLOOR_BYTES), REFUSAL_LOG_CEILING_BYTES))


def _note_refusal(jpath: Path, exc: BaseException) -> None:
    """Best effort, never raises: one row in ``<journal>.refusals~`` (size-bounded) and one stderr line."""
    row = {
        "schema": REFUSAL_SCHEMA,
        "ts": _now_iso(),
        "pid": os.getpid(),
        "error": type(exc).__name__,
        "detail": str(exc)[:300],
    }
    line = json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n"
    try:
        print(f"money_hash_chain: append refused: {line.strip()}", file=sys.stderr)
    except Exception:  # noqa: BLE001
        pass
    try:
        rpath = _sidecar(jpath, REFUSALS_SUFFIX)
        try:
            size = os.lstat(rpath).st_size
        except FileNotFoundError:
            size = 0
        bound = _refusal_log_bound(jpath.parent)
        if size >= bound:
            return  # full: the REFUSAL_LOG_FULL row below was already written
        if size + len(line) > bound:
            line = json.dumps({"schema": REFUSAL_SCHEMA, "ts": row["ts"], "pid": row["pid"],
                               "error": "REFUSAL_LOG_FULL", "detail": f"bound {bound} bytes reached; later "
                               f"refusals on stderr only"}, separators=(",", ":"), sort_keys=True) + "\n"
            line = line + " " * max(0, bound - size - len(line))  # pad so the file is at the bound
        fd = os.open(rpath, os.O_WRONLY | os.O_APPEND | os.O_CREAT | _O_NOFOLLOW | _O_CLOEXEC, 0o644)
        try:
            os.write(fd, line.encode("utf-8"))
        finally:
            os.close(fd)
    except Exception:  # noqa: BLE001
        pass


def _unlink_quiet(path: Path) -> None:
    try:
        os.unlink(path)
    except OSError:
        pass


def _create_journal(jpath: Path, st: Optional[os.stat_result], record_type: str, body: Dict[str, Any],
                    source: str, *, explicit_path: bool) -> Dict[str, Any]:
    """Absent or empty journal: genesis + the first record, created whole, under the lock."""
    evidence = _booked_money_evidence(jpath, include_system_dir=not explicit_path)
    if evidence:
        raise MoneyJournalMissing(
            f"money journal {jpath.name} is {'absent' if st is None else 'empty'} but this host has booked "
            f"money ({'; '.join(evidence[:4])}): restore the journal from backup; a new chain is never started "
            f"here; record NOT appended"
        )
    _remove_stale_temps(jpath)
    g_entry, g_line = _genesis_line(source)
    entry, line = _entry_line(record_type, body, seq=1, prev_hash=g_entry["entry_hash"], source=source,
                              handling_state="unhandled_fault")
    tmp = _temp_name(jpath)
    try:
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | _O_NOFOLLOW | _O_CLOEXEC, 0o644)
    except OSError as exc:
        raise MoneyJournalWriteError(f"cannot create {tmp.name}: {type(exc).__name__}: {exc}") from exc
    try:
        try:
            _write_all(fd, g_line + line)
            _full_sync(fd)
        finally:
            os.close(fd)
        _assert_lock_current()
        if st is None:
            os.link(tmp, jpath)  # exclusive: fails if anything appeared at the path meanwhile
            _unlink_quiet(tmp)  # the journal exists now; a leftover temp is removed by the next create
        else:
            now = _lstat_regular(jpath, "money journal")
            if now is None or now.st_size != 0 or (now.st_dev, now.st_ino) != (st.st_dev, st.st_ino):
                raise MoneyJournalBroken(f"money journal {jpath.name} changed under the writer lock")
            os.replace(tmp, jpath)
        _sync_dir(jpath.parent)
    except MoneyJournalError:
        _unlink_quiet(tmp)
        raise
    except OSError as exc:
        _unlink_quiet(tmp)
        raise MoneyJournalWriteError(
            f"creating money journal {jpath.name}: {type(exc).__name__}: {exc}; record NOT appended"
        ) from exc
    return entry


def _recovery_payload(event: Dict[str, Any], qpath: Path, *, resumed: bool) -> Dict[str, Any]:
    out = {
        "kind": event.get("kind"),
        "event_id": event.get("event_id"),
        "quarantine_file": qpath.name if event.get("kind") in (RECOVERY_TORN_TAIL, RECOVERY_UNLOCKED_APPEND) else None,
        "offset": event.get("offset"),
        "length": event.get("length"),
        "sha256": event.get("sha256"),
        "after_seq": event.get("after_seq"),
        "after_hash": event.get("after_hash"),
        "resumed_after_crash": resumed,
    }
    if event.get("padding_length"):
        out["padding_length"] = event["padding_length"]
    if event.get("supersedes_unconfirmed"):
        out["supersedes_unconfirmed"] = event["supersedes_unconfirmed"]
    return out


def _append_locked(jpath: Path, record_type: str, body: Dict[str, Any], source: str,
                   *, explicit_path: bool) -> Dict[str, Any]:
    """Everything between taking and releasing the writer lock."""
    st = _lstat_regular(jpath, "money journal")
    if st is not None:
        _require_single_name(st, jpath)
    if st is None or st.st_size == 0:
        if os.path.lexists(_sidecar(jpath, QUARANTINE_SUFFIX)):
            raise MoneyJournalMissing(
                f"money journal {jpath.name} is {'absent' if st is None else 'empty'} but a quarantine file "
                f"exists beside it (the journal held records): restore the journal from backup; record NOT appended"
            )
        return _create_journal(jpath, st, record_type, body, source, explicit_path=explicit_path)

    qpath = _sidecar(jpath, QUARANTINE_SUFFIX)
    try:
        fd = os.open(jpath, os.O_RDWR | os.O_APPEND | _O_NOFOLLOW | _O_CLOEXEC)
    except OSError as exc:
        raise MoneyJournalWriteError(f"cannot open money journal {jpath.name}: {type(exc).__name__}: {exc}") from exc
    old_fd: Optional[int] = None
    old_size = 0
    try:
        fst = os.fstat(fd)
        if not _stat.S_ISREG(fst.st_mode) or (fst.st_dev, fst.st_ino) != (st.st_dev, st.st_ino):
            raise MoneyJournalNotRegularFile(f"money journal {jpath.name} was swapped while opening; refusing")
        _require_single_name(fst, jpath)
        size = fst.st_size
        try:
            frag_start, lines, frag = _scan_back(fd, size, 2)
        except OSError as exc:
            raise MoneyJournalWriteError(f"cannot read money journal tail: {type(exc).__name__}: {exc}") from exc
        q = _q_state(qpath)
        pending = q["pending"][-1] if q["pending"] else None  # the newest unconfirmed event
        mode = _stat.S_IMODE(fst.st_mode)

        if frag:  # bytes after the last newline: decided by the tail table
            link, new_fd = _recover_tail(fd, jpath, qpath, q, pending, size, frag_start, lines, frag, mode, source)
            if new_fd is not None:  # the journal was replaced: append to the new file
                old_fd, old_size = fd, size
                fd = new_fd
        else:
            link = _clean_tail_link(lines, jpath)
            for ev in q["pending"]:  # oldest first; each is confirmed, completed or marked unverified
                link = _resolve_pending(fd, jpath, qpath, ev, link, mode, source,
                                        size=int(link.get("file_size", size)))

        # The size this writer expects: what it read (clean tail) or what its own recovery left.
        # R-G2: the size this writer read (clean tail) or made itself (recovery), recorded at
        # the time of its own write, never re-read after its syncs and confirmation rows.
        expect = int(link.get("file_size", size))
        if old_fd is not None:  # S5: a last look at the replaced inode immediately before letting it go
            try:
                _check_unlocked_growth(old_fd, old_size, jpath, qpath, mode, link)
            finally:
                os.close(old_fd)
                old_fd = None
        entry, line = _entry_line(record_type, body, seq=link["seq"] + 1, prev_hash=link["hash"], source=source,
                                  handling_state="unhandled_fault")
        _append_bytes(fd, line, f"money journal append {jpath.name}", expect_size=expect)
        return entry
    finally:
        os.close(fd)
        if old_fd is not None:
            os.close(old_fd)


def _check_unlocked_growth(old_fd: int, size: int, jpath: Path, qpath: Path, mode: int,
                           link: Dict[str, Any]) -> None:
    """If the replaced inode grew (an unlocked, old-code writer appended to it), quarantine and refuse."""
    grown = os.fstat(old_fd).st_size
    if grown <= size:
        return
    lost = os.pread(old_fd, grown - size, size)
    _q_append(qpath, {
        "schema": QUARANTINE_SCHEMA, "row": "event", "event_id": uuid.uuid4().hex,
        "kind": RECOVERY_UNLOCKED_APPEND, "ts": _now_iso(), "journal": jpath.name,
        "offset": size, "length": len(lost), "sha256": hashlib.sha256(lost).hexdigest(),
        "after_seq": link["seq"], "after_hash": link["hash"],
        "encoding": "base64", "bytes_b64": base64.b64encode(lost).decode("ascii"),
    }, seal=False, mode=mode)
    raise MoneyJournalBroken(
        f"an unlocked writer appended {len(lost)} bytes to {jpath.name} during the recovery; they are in "
        f"{qpath.name}; restart every writer on the locking code; record NOT appended"
    )


def _clean_tail_link(lines: List[Tuple[int, bytes]], jpath: Path) -> Dict[str, Any]:
    """The journal ends in a newline: its last record must verify and chain onto the one before it."""
    if not lines:
        raise MoneyJournalBroken(
            f"money journal {jpath.name} has bytes but no record (blank lines only); record NOT appended"
        )
    tail = _parse_record(lines[-1][1])
    if tail is None:
        raise MoneyJournalBroken(
            f"money journal {jpath.name}: last line (offset {lines[-1][0]}) is not a valid record; this is not a "
            f"torn tail (it ends in a newline); run the read-only --verify-only check; record NOT appended"
        )
    if len(lines) >= 2:
        before = _parse_record(lines[-2][1])
        if before is None or tail["prev"] != before["hash"]:
            raise MoneyJournalBroken(
                f"money journal {jpath.name}: last record does not chain onto the record before it; "
                f"record NOT appended"
            )
    elif tail["prev"] != GENESIS_PREV:
        raise MoneyJournalBroken(f"money journal {jpath.name}: sole record is not a chain head; record NOT appended")
    return tail


def _recover_tail(fd: int, jpath: Path, qpath: Path, q: Dict[str, Any], pending: Optional[Dict[str, Any]],
                  size: int, frag_start: int, lines: List[Tuple[int, bytes]], frag: bytes, mode: int,
                  source: str) -> Tuple[Dict[str, Any], Optional[int]]:
    """Bytes after the last newline, under the lock: ``_judge_tail`` decides.

    Returns ``(link, new_fd)``: the chain link to append after, and an open fd on
    the replacement journal when the journal was replaced (None when repaired in place).
    """
    if frag_start == 0:
        last = None
    else:
        v = _verify_prefix(fd, frag_start, jpath)
        last = _parse_record(lines[-1][1]) if lines else None
        if v.get("ok") is not True or last is None or v.get("head_hash") != last["hash"]:
            raise MoneyJournalBroken(
                f"money journal {jpath.name}: the records before the last newline do not verify "
                f"({v.get('fault')}: {(v.get('errors') or [''])[0]}); a broken chain is not a torn tail; "
                f"record NOT appended"
            )
    outcome, frag_rec, pad, reason = _judge_tail(frag, last["hash"] if last else GENESIS_PREV)
    if outcome == TAIL_REFUSE:
        raise MoneyJournalBroken(
            f"money journal {jpath.name}: bytes after the last newline (offset {frag_start}, {len(frag)} bytes): "
            f"{reason}; that is a broken chain, not a torn tail; record NOT appended"
        )
    if last is None and outcome != TAIL_KEEP:
        raise MoneyJournalBroken(
            f"money journal {jpath.name} holds {size} bytes and no valid record (garbage from byte 0); "
            f"restore from backup; record NOT appended"
        )
    kind = RECOVERY_NEWLINE if outcome == TAIL_KEEP else RECOVERY_TORN_TAIL
    sha = hashlib.sha256(frag).hexdigest()
    resumed = bool(pending and pending.get("kind") == kind and pending.get("offset") == frag_start
                   and pending.get("length") == len(frag) and pending.get("sha256") == sha)
    if resumed:
        event = pending
    else:
        event = {
            "schema": QUARANTINE_SCHEMA,
            "row": "event",
            "event_id": uuid.uuid4().hex,
            "kind": kind,
            "ts": _now_iso(),
            "journal": jpath.name,
            "offset": frag_start,
            "length": len(frag),
            "sha256": sha,
            "after_seq": last["seq"] if last else None,
            "after_hash": last["hash"] if last else None,
            "reason": reason,
        }
        if pad:
            event["padding_length"] = pad
        if kind == RECOVERY_TORN_TAIL:
            event["encoding"] = "base64"
            event["bytes_b64"] = base64.b64encode(frag).decode("ascii")
        if pending is not None:
            event["supersedes_unconfirmed"] = pending.get("event_id")
        _q_append(qpath, event, seal=q["seal"], mode=mode)  # fsynced before the journal changes

    if outcome == TAIL_KEEP and not pad:  # in place: the bytes only grow
        repaired = _append_bytes(fd, b"\n", f"newline repair {jpath.name}", expect_size=size)
        return _write_audit(fd, jpath, qpath, event, frag_rec, mode, source, resumed=resumed,
                            expect_size=repaired), None
    if outcome == TAIL_KEEP:  # the padding must go: replace with prefix + the record + newline
        keep = frag[: len(frag) - pad] + b"\n"
        return _replace_journal(fd, jpath, qpath, event, frag_rec, size, frag_start, keep, mode, source,
                                resumed=resumed)
    return _replace_journal(fd, jpath, qpath, event, last, size, frag_start, b"", mode, source, resumed=resumed)


def _replace_journal(fd: int, jpath: Path, qpath: Path, event: Dict[str, Any], link: Dict[str, Any],
                     size: int, frag_start: int, keep: bytes, mode: int, source: str,
                     *, resumed: bool) -> Tuple[Dict[str, Any], int]:
    """Atomic replace: temp = valid prefix [+ kept record] + recovery record, fsync, rename, dir fsync.

    Not truncate-in-place: a reader that already holds the journal open would
    then read the old torn bytes followed by new bytes from the same offset (a
    mix the gate would latch as a broken chain). With a rename every reader
    sees the whole old file or the whole new one. Safe for writers because the
    lock is on the sidecar, which the rename does not touch.
    """
    body = _recovery_payload(event, qpath, resumed=resumed)
    body.setdefault("record_type", RECOVERY_RECORD_TYPE)
    entry, line = _entry_line(RECOVERY_RECORD_TYPE, body, seq=link["seq"] + 1, prev_hash=link["hash"],
                              source=f"money_hash_chain:recovery({source})"[:200],
                              handling_state="n/a_synchronous_only")
    _remove_stale_temps(jpath)
    tmp = _temp_name(jpath)
    try:
        tfd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | _O_NOFOLLOW | _O_CLOEXEC, 0o600)
    except OSError as exc:
        raise MoneyJournalWriteError(f"cannot create {tmp.name}: {type(exc).__name__}: {exc}; journal unchanged") from exc
    try:
        try:
            os.fchmod(tfd, mode)
            off = 0
            while off < frag_start:
                chunk = os.pread(fd, min(1 << 20, frag_start - off), off)
                if not chunk:
                    raise OSError(f"short read at offset {off}")
                _write_all(tfd, chunk)
                off += len(chunk)
            _write_all(tfd, keep + line)
            _full_sync(tfd)
            tst = os.fstat(tfd)
        finally:
            os.close(tfd)
        now = os.fstat(fd).st_size
        if now != size:
            raise MoneyJournalBroken(
                f"money journal {jpath.name} grew from {size} to {now} bytes under the writer lock (an unlocked "
                f"writer?); torn tail left in place; record NOT appended"
            )
        _assert_lock_current()
        os.replace(tmp, jpath)
    except MoneyJournalError:
        _unlink_quiet(tmp)
        raise
    except OSError as exc:
        _unlink_quiet(tmp)
        raise MoneyJournalWriteError(
            f"replacing {jpath.name} without its torn tail: {type(exc).__name__}: {exc}; journal unchanged; "
            f"record NOT appended"
        ) from exc
    try:
        _sync_dir(jpath.parent)
        nfd = os.open(jpath, os.O_RDWR | os.O_APPEND | _O_NOFOLLOW | _O_CLOEXEC)
    except OSError as exc:
        raise MoneyJournalWriteError(
            f"after replacing {jpath.name}: {type(exc).__name__}: {exc}; the next append finishes the recovery; "
            f"record NOT appended"
        ) from exc
    try:
        nst = os.fstat(nfd)
        if (nst.st_dev, nst.st_ino) != (tst.st_dev, tst.st_ino):
            raise MoneyJournalBroken(f"money journal {jpath.name} was swapped right after the recovery; refusing")
        _confirm(qpath, event, entry, mode)
        new_link = {"seq": entry["seq"], "prev": entry["prev_hash"], "hash": entry["entry_hash"], "entry": entry,
                    "file_size": tst.st_size}  # R-G2: the size of the file this writer wrote
        _check_unlocked_growth(fd, size, jpath, qpath, mode, new_link)
    except BaseException:
        os.close(nfd)
        raise
    return new_link, nfd


def _write_audit(fd: int, jpath: Path, qpath: Path, event: Dict[str, Any], link: Dict[str, Any], mode: int,
                 source: str, *, resumed: bool, expect_size: int) -> Dict[str, Any]:
    """Append the chained recovery record, then confirm the event in the quarantine file."""
    body = _recovery_payload(event, qpath, resumed=resumed)
    body.setdefault("record_type", RECOVERY_RECORD_TYPE)
    entry, line = _entry_line(RECOVERY_RECORD_TYPE, body, seq=link["seq"] + 1, prev_hash=link["hash"],
                              source=f"money_hash_chain:recovery({source})"[:200],
                              handling_state="n/a_synchronous_only")
    size_after = _append_bytes(fd, line, f"recovery record {jpath.name}", expect_size=expect_size)
    _confirm(qpath, event, entry, mode)
    return {"seq": entry["seq"], "prev": entry["prev_hash"], "hash": entry["entry_hash"], "entry": entry,
            "file_size": size_after}


def _confirm(qpath: Path, event: Dict[str, Any], entry: Dict[str, Any], mode: int) -> None:
    q = _q_state(qpath)
    _q_append(qpath, {
        "schema": QUARANTINE_SCHEMA,
        "row": "audited",
        "event_id": event.get("event_id"),
        "ts": _now_iso(),
        "audit_seq": entry.get("seq"),
        "audit_entry_hash": entry.get("entry_hash"),
    }, seal=q["seal"], mode=mode)


def _resolve_pending(fd: int, jpath: Path, qpath: Path, pending: Dict[str, Any], link: Dict[str, Any],
                     mode: int, source: str, *, size: int) -> Dict[str, Any]:
    """One unconfirmed recovery event and a clean journal tail. The journal decides (B25).

    1. Its recovery record is the tail, or anywhere in the journal -> confirm it
       (a crash after the record, or a torn ``audited`` row, R5). Never booked twice.
    2. The journal corroborates it -> write the late recovery record: a newline
       repair whose bytes are at its offset followed by the newline, or an unlocked
       append whose ``after_hash`` record is in the journal.
    3. Otherwise (a torn-tail event, whose recovery record the atomic replace always
       carries, or a hand-written or foreign event) -> mark it ``unverified`` in the
       sidecar; nothing is written to the journal.
    """
    tail_entry = link.get("entry") or {}
    tail_payload = tail_entry.get("payload") if isinstance(tail_entry.get("payload"), dict) else {}
    if tail_entry.get("record_type") == RECOVERY_RECORD_TYPE and tail_payload.get("event_id") == pending.get("event_id"):
        _confirm(qpath, pending, tail_entry, mode)  # crashed after the audit record, before the confirmation
        return link
    earlier = _find_recovery_entry(fd, str(pending.get("event_id") or ""))
    if earlier is not None:
        _confirm(qpath, pending, earlier, mode)
        return link
    why = _corroboration_gap(fd, pending)
    if why is None:
        return _write_audit(fd, jpath, qpath, pending, link, mode, source, resumed=True, expect_size=size)
    q = _q_state(qpath)
    _q_append(qpath, {
        "schema": QUARANTINE_SCHEMA,
        "row": "unverified",
        "event_id": pending.get("event_id"),
        "ts": _now_iso(),
        "reason": why,
    }, seal=q["seal"], mode=mode)
    return link


def _corroboration_gap(fd: int, ev: Dict[str, Any]) -> Optional[str]:
    """None when the journal corroborates the event, else why not. Never raises."""
    try:
        kind = ev.get("kind")
        if kind == RECOVERY_NEWLINE:
            off, length, sha = ev.get("offset"), ev.get("length"), ev.get("sha256")
            if not (isinstance(off, int) and isinstance(length, int) and off >= 0 and length > 0
                    and isinstance(sha, str)):
                return "newline event without a usable offset / length / sha256"
            got = os.pread(fd, length + 1, off)
            if len(got) != length + 1 or got[-1:] != b"\n" or hashlib.sha256(got[:-1]).hexdigest() != sha:
                return "the journal does not hold the repaired record at the event's offset"
            return None
        if kind == RECOVERY_UNLOCKED_APPEND:
            after = ev.get("after_hash")
            if isinstance(after, str) and len(after) == 64 and _journal_has_entry_hash(fd, after):
                return None
            return "the record the unlocked append followed is not in the journal"
        if kind == RECOVERY_TORN_TAIL:
            return "a torn-tail event whose recovery record is not in the journal (the replace carries it)"
        return f"unknown event kind {str(kind)[:40]!r}"
    except Exception as exc:  # noqa: BLE001
        return f"cannot check against the journal ({type(exc).__name__})"


def _journal_has_entry_hash(fd: int, entry_hash: str) -> bool:
    needle = entry_hash.encode("ascii")
    for raw in io.BufferedReader(_BoundedReader(fd, os.fstat(fd).st_size)):
        if needle in raw:
            rec = _parse_record(raw)
            if rec is not None and rec["hash"] == entry_hash:
                return True
    return False


def _find_recovery_entry(fd: int, event_id: str) -> Optional[Dict[str, Any]]:
    """The JOURNAL_RECOVERY record for ``event_id`` anywhere in the journal (pread stream), or None."""
    if not event_id:
        return None
    needle = event_id.encode("ascii", "replace")
    stream = io.BufferedReader(_BoundedReader(fd, os.fstat(fd).st_size))
    for raw in stream:
        if needle not in raw:
            continue
        rec = _parse_record(raw)
        if rec is None:
            continue
        e = rec["entry"]
        pl = e.get("payload") if isinstance(e.get("payload"), dict) else {}
        if e.get("record_type") == RECOVERY_RECORD_TYPE and pl.get("event_id") == event_id:
            return e
    return None


def append_money_record(
    record_type: str,
    payload: Dict[str, Any],
    *,
    source: str = "money_hash_chain",
    cycle_id: Optional[Any] = None,
    path: Optional[Path] = None,
    lock_wait_s: Optional[float] = None,
) -> Dict[str, Any]:
    """Append one hash-chained money-boundary record under the cross-process writer lock.

    Returns the record written. Raises a ``MoneyJournalError`` subclass when it
    refuses (lock not acquired within ``lock_wait_bound_s``, broken chain,
    journal missing on a host that booked money, non-regular or hard-linked
    journal, network filesystem, I/O error or fsync deadline); the record is then
    NOT in the journal and the caller must fail its own operation. Never raises
    a bare OSError. Record format and hashing are unchanged.
    """
    explicit = path is not None
    jpath = Path(path) if path is not None else _journal_path()
    try:
        if not jpath.name or jpath.name in (".", ".."):
            raise MoneyJournalNotRegularFile(f"money journal path {str(jpath)!r} names no file; record NOT appended")
        body = dict(payload)
        body.setdefault("record_type", record_type)
        if cycle_id is not None:
            body["cycle_id"] = cycle_id
        wait_s = lock_wait_bound_s(lock_wait_s)
        try:
            jpath.parent.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            raise MoneyJournalLockError(
                f"cannot create the journal directory: {type(exc).__name__}: {exc}; record NOT appended"
            ) from exc
        _require_local_filesystem(jpath.parent)
        with _writer_lock(jpath, wait_s):
            return _append_locked(jpath, record_type, body, source, explicit_path=explicit)
    except MoneyJournalError as exc:
        _note_refusal(jpath, exc)
        raise
    except OSError as exc:  # never a bare OSError out of the writer
        wrapped = MoneyJournalWriteError(f"{type(exc).__name__}: {exc}; record NOT appended")
        _note_refusal(jpath, wrapped)
        raise wrapped from exc
    except Exception as exc:
        _note_refusal(jpath, exc)
        raise


def find_attempt_record(attempt_id: str, path: Optional[Path] = None) -> Optional[Dict[str, Any]]:
    """The newest journal record whose payload ``attempt_id`` equals ``attempt_id``. Read-only; never raises.

    Used by a caller that retries a step after a crash between its journal append
    and its own state change, so the retry reuses the row instead of booking a
    second one. Takes no lock, creates nothing; None when absent or unreadable.
    """
    if not attempt_id:
        return None
    jpath = Path(path) if path is not None else _journal_path()
    found: Optional[Dict[str, Any]] = None
    needle = attempt_id.encode("utf-8")
    try:
        with open(jpath, "rb") as fh:
            for raw in fh:
                if needle not in raw:
                    continue
                rec = _parse_record(raw)
                if rec is None:
                    continue
                pl = rec["entry"].get("payload")
                if isinstance(pl, dict) and pl.get("attempt_id") == attempt_id:
                    found = rec["entry"]
    except Exception:  # noqa: BLE001
        return None
    return found


def writer_events_summary(path: Optional[Path] = None) -> Dict[str, Any]:
    """Recovery and refusal counts from the writer's sidecars. Read-only; never raises; creates nothing.

    ``quarantine_events``: recovery events recorded (torn tails quarantined,
    missing newlines repaired, unlocked appends caught); ``quarantine_unconfirmed``:
    events whose chained recovery record is not yet confirmed (a crash mid-recovery;
    the next append finishes it); ``append_refusals``: rows in the refusal log
    (``refusal_log_full`` when its bound was reached); ``malformed_rows``:
    unparseable sidecar lines. A sidecar that exists but cannot be read sets
    ``error`` and leaves the counts None.
    """
    jpath = Path(path) if path is not None else _journal_path()
    out: Dict[str, Any] = {
        "quarantine_events": 0,
        "quarantine_unconfirmed": 0,
        "quarantine_unverified": 0,
        "append_refusals": 0,
        "malformed_rows": 0,
        "last_event_ts": None,
        "last_refusal_ts": None,
        "refusal_log_full": False,
    }
    try:
        events: Dict[str, str] = {}
        audited, unverified = set(), set()
        for row in _sidecar_rows(_sidecar(jpath, QUARANTINE_SUFFIX), out):
            if row.get("row") == "event":
                events[str(row.get("event_id"))] = str(row.get("ts"))
                out["last_event_ts"] = row.get("ts")
            elif row.get("row") == "audited":
                audited.add(str(row.get("event_id")))
            elif row.get("row") == "unverified":
                unverified.add(str(row.get("event_id")))
        out["quarantine_events"] = len(events)
        out["quarantine_unverified"] = len(set(events) & unverified)
        out["quarantine_unconfirmed"] = len(set(events) - audited - unverified)
        n = 0
        for row in _sidecar_rows(_sidecar(jpath, REFUSALS_SUFFIX), out):
            if row.get("error") == "REFUSAL_LOG_FULL":
                out["refusal_log_full"] = True
                continue
            n += 1
            out["last_refusal_ts"] = row.get("ts")
        out["append_refusals"] = n
    except Exception as exc:  # noqa: BLE001
        for k in ("quarantine_events", "quarantine_unconfirmed", "quarantine_unverified", "append_refusals"):
            out[k] = None
        out["error"] = f"{type(exc).__name__}: {exc}"[:200]
    return out


def _sidecar_rows(path: Path, out: Dict[str, Any]) -> Iterator[Dict[str, Any]]:
    try:
        st = os.lstat(path)
    except (FileNotFoundError, NotADirectoryError):
        return
    if not _stat.S_ISREG(st.st_mode):
        raise OSError(f"{path.name} is not a regular file")
    with open(path, "rb") as fh:
        for raw in fh:
            if not raw.strip():
                continue
            try:
                row = json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError, ValueError, RecursionError):
                out["malformed_rows"] += 1
                continue
            if isinstance(row, dict):
                yield row
            else:
                out["malformed_rows"] += 1


def _verify_stream(lines: Iterable[str], jpath: Path) -> Dict[str, Any]:
    """Head-to-tail verification of journal lines (shared by verify_chain and the CLI).

    Never raises on any input: a non-JSON line (including over-deep nesting or an
    over-long integer literal), a JSON value that is not an object, a ``seq``
    that is not a finite integer, a field that cannot be hashed (for example a
    lone surrogate) or an undecodable byte is a failed verdict.
    """
    expected_prev = GENESIS_PREV
    count = 0
    last_hash = GENESIS_PREV
    errors: List[str] = []
    fault: Optional[str] = None
    line_no = 0
    try:
        for line_no, line in enumerate(lines, 1):
            line = line.strip()
            if not line:
                continue
            try:
                entry = json.loads(line)
            except (ValueError, RecursionError) as exc:  # JSONDecodeError is a ValueError
                errors.append(f"line {line_no}: json {exc}"[:300])
                fault = FAULT_MALFORMED
                break
            if not isinstance(entry, dict):
                errors.append(f"line {line_no}: not a JSON object ({type(entry).__name__})")
                fault = FAULT_MALFORMED
                break
            prev = str(entry.get("prev_hash") or "")
            try:
                seq = int(entry.get("seq", -1))
            except (TypeError, ValueError, OverflowError):
                errors.append(f"line {line_no}: seq is not an integer ({entry.get('seq')!r})"[:300])
                fault = FAULT_MALFORMED
                break
            ts = str(entry.get("ts") or "")
            payload = entry.get("payload") if isinstance(entry.get("payload"), dict) else {}
            claimed = str(entry.get("entry_hash") or "")
            if prev != expected_prev:
                errors.append(
                    f"line {line_no} seq={seq}: prev_hash mismatch "
                    f"expected={expected_prev[:12]}… got={prev[:12]}…"
                )
                fault = FAULT_PREV
                break
            try:
                recomputed = compute_entry_hash(prev, payload, ts=ts, seq=seq)
            except Exception as exc:  # noqa: BLE001  (e.g. UnicodeEncodeError on a lone surrogate)
                errors.append(f"line {line_no} seq={seq}: cannot hash record ({type(exc).__name__})")
                fault = FAULT_MALFORMED
                break
            if recomputed != claimed:
                errors.append(
                    f"line {line_no} seq={seq}: entry_hash mismatch "
                    f"recomputed={recomputed[:12]}… claimed={claimed[:12]}…"
                )
                fault = FAULT_HASH
                break
            expected_prev = claimed
            last_hash = claimed
            count += 1
    except UnicodeDecodeError as exc:
        # The bytes were read; they are not UTF-8 (binary damage, a torn multibyte
        # sequence): content corruption, a chain fault -- not an I/O failure.
        errors.append(f"line {line_no + 1}: not UTF-8 ({exc.reason} at byte {exc.start})"[:300])
        fault = FAULT_MALFORMED
    except OSError as exc:
        errors.append(f"line {line_no + 1}: unreadable {type(exc).__name__}: {exc}"[:300])
        fault = FAULT_UNREADABLE
    except Exception as exc:  # noqa: BLE001  (never raise out of the verifier; fail closed)
        errors.append(f"line {line_no + 1}: unreadable {type(exc).__name__}"[:300])
        fault = FAULT_UNREADABLE
    if fault is None and count == 0:
        fault = FAULT_EMPTY
    return {
        "ok": len(errors) == 0 and count > 0,
        "entries": count,
        "head_hash": last_hash if count else None,
        "tail_hash": last_hash if count else None,
        "errors": errors,
        "fault": fault,
        "path": str(jpath),
        "timestamp": _now_iso(),
    }


def _not_readable(jpath: Path, fault: str, detail: Optional[str] = None) -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "ok": False,
        "error": fault,
        "fault": fault,
        "path": str(jpath),
        "entries": 0,
    }
    if detail:
        out["errors"] = [detail]
    return out


def _journal_problem(jpath: Path) -> Optional[Dict[str, Any]]:
    """None when ``jpath`` is an existing regular file, else the failed verdict. Never raises.

    Every filesystem touch before the read happens here, inside the handler:
    absent (or a non-directory parent) -> journal_missing; any other OSError
    (unreadable parent directory, name too long, symlink loop), a bad path value,
    or something that is not a regular file -> journal_unreadable.
    """
    try:
        st = os.stat(jpath)
    except (FileNotFoundError, NotADirectoryError):
        return _not_readable(jpath, FAULT_MISSING)
    except (OSError, ValueError) as exc:
        return _not_readable(jpath, FAULT_UNREADABLE, f"{type(exc).__name__}: {exc}"[:300])
    if not _stat.S_ISREG(st.st_mode):
        return _not_readable(jpath, FAULT_UNREADABLE, "not a regular file")
    return None


def verify_chain(path: Optional[Path] = None) -> Dict[str, Any]:
    """Head-to-tail verification. Returns integrity verdict. Read-only; never raises."""
    jpath = Path(path) if path is not None else _journal_path()
    problem = _journal_problem(jpath)
    if problem is not None:
        return problem
    try:
        with open(jpath, "r", encoding="utf-8") as fh:
            return _verify_stream(fh, jpath)
    except (OSError, ValueError) as exc:
        return _not_readable(jpath, FAULT_UNREADABLE, f"{type(exc).__name__}: {exc}"[:300])


def _surface_fields(v: Dict[str, Any]) -> Dict[str, Any]:
    """The verdict fields shared by chain_status() and the CLI, so both always agree.

    A failed verdict always names at least one error (the fault when nothing else).
    """
    raw = v.get("errors")
    errors = [str(e) for e in raw] if isinstance(raw, list) else ([str(raw)] if raw else [])
    if not errors and v.get("error"):
        errors = [str(v.get("error"))]
    if not errors and v.get("ok") is not True:
        errors = [str(v.get("fault") or "verify_not_ok")]
    return {
        "integrity": "OK" if v.get("ok") is True else "FAIL",
        "entries": v.get("entries"),
        "head_hash": v.get("head_hash"),
        "tail_hash": v.get("tail_hash"),
        "errors": errors,
        "fault": v.get("fault"),
        "path": v.get("path"),
    }


def chain_status(path: Optional[Path] = None) -> Dict[str, Any]:
    """Operator-facing chain status surface."""
    v = verify_chain(path=path)
    return {
        "source": "money_hash_chain",
        **_surface_fields(v),
        "timestamp": _now_iso(),
        "handling_state": "unhandled_fault" if not v.get("ok") else "n/a_synchronous_only",
    }


def hash_chain_integrity_attestation(path: Optional[Path] = None) -> Dict[str, Any]:
    v = verify_chain(path=path)
    return {
        "attestation": "HASH_CHAIN_INTEGRITY_ATTESTATION",
        "wave": "WAVE_3_MONEY_RECORD_TRUST",
        "status": "PASS" if v.get("ok") else "FAIL",
        "verification": v,
        "timestamp": _now_iso(),
        "ssot_journal": str(path or _journal_path()),
        "design": "dedicated_money_journal_election_B_no_lifecycle_body_mutation",
    }


# --------------------------------------------------------------------------- CLI
# Read-only. There is no append flag: no caller, smoke or doc needs a CLI append
# (importers call append_money_record directly), so the old SELF_CHECK append
# was removed rather than kept behind a flag (read-only CLI).


def _read_settled_snapshot(jpath: Path) -> bytes:
    data = jpath.read_bytes()
    tries = 1
    while (not data or not data.endswith(b"\n")) and tries < SNAPSHOT_SETTLE_TRIES:
        time.sleep(SNAPSHOT_SETTLE_SLEEP_S)
        data = jpath.read_bytes()
        tries += 1
    return data


def verify_settled(path: Optional[Path] = None) -> Dict[str, Any]:
    """verify_chain() over one settled byte snapshot. Read-only; never raises on bad data.

    Same verdict dict as verify_chain(). Difference: an in-flight append (snapshot
    not ending in a newline) is given the bounded settle re-read first, so a
    reader racing a writer does not report a half-written last line as a broken
    chain. Used by the CLI, the daily attestation and the observation gate.
    """
    jpath = Path(path) if path is not None else _journal_path()
    problem = _journal_problem(jpath)
    if problem is not None:
        return problem
    try:
        data = _read_settled_snapshot(jpath)
    except (OSError, ValueError) as exc:
        return _not_readable(jpath, FAULT_UNREADABLE, f"{type(exc).__name__}: {exc}"[:300])
    return _verify_stream(io.TextIOWrapper(io.BytesIO(data), encoding="utf-8"), jpath)


def verify_only(path: Optional[Path] = None) -> Tuple[int, Dict[str, Any]]:
    """Read-only verify for the CLI: (exit_code, machine-readable result). Never writes."""
    v = verify_settled(path)
    ok = v.get("ok") is True
    if ok:
        code, verdict = EXIT_OK, "OK"
    elif v.get("fault") in _INTEGRITY_FAULTS:
        code, verdict = EXIT_CHAIN_FAIL, "FAIL"
    else:  # missing / unreadable / empty / malformed / unknown: fail closed
        code, verdict = EXIT_UNREADABLE, "UNREADABLE"
    return code, {
        "source": "money_hash_chain",
        "mode": "verify_only",
        "writes": 0,
        "ok": ok,
        "verdict": verdict,
        "exit_code": code,
        **_surface_fields(v),
        "timestamp": _now_iso(),
    }


_EPILOG = """\
This command never writes: it does not append to, create or lock the money
journal or its directory, so it is safe before and after every ceremony step.

exit codes:
  0  chain OK
  1  chain FAIL (entry_hash or prev_hash mismatch)
  2  usage error (bare invocation, unknown flag, empty --path)
  3  journal missing, unreadable, empty or holding a malformed line

A missing journal (exit 3) is expected only before any record has been booked.
"""


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="money_hash_chain.py",
        description="Verify the hash-chained money journal (read-only).",
        epilog=_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        allow_abbrev=False,
    )
    p.add_argument("command", nargs="?", choices=["verify"], help="same as --verify-only")
    p.add_argument("--verify-only", action="store_true", help="verify the chain head to tail; never writes")
    p.add_argument(
        "--path",
        default=None,
        help="journal file to read (default: $BRAE_SAFETY_JOURNAL_PATH, else the repo data journal)",
    )
    return p


def main(argv: Optional[List[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)  # usage error -> exit 2, --help -> exit 0; neither writes
    if not (args.verify_only or args.command == "verify"):
        parser.print_usage(sys.stderr)
        print(
            "money_hash_chain.py: error: nothing to do; run with --verify-only "
            "(read-only). This CLI never writes the money journal.",
            file=sys.stderr,
        )
        return EXIT_USAGE
    if args.path is not None and not args.path.strip():
        parser.error("--path must name a journal file; an empty --path is not the default journal")
    try:
        code, out = verify_only(Path(args.path) if args.path is not None else None)
    except Exception as exc:  # noqa: BLE001  (verify_only never raises; never traceback regardless)
        code = EXIT_UNREADABLE
        out = {"source": "money_hash_chain", "mode": "verify_only", "writes": 0, "ok": False,
               "verdict": "UNREADABLE", "exit_code": code, "integrity": "FAIL",
               "fault": FAULT_UNREADABLE, "errors": [f"verify raised {type(exc).__name__}"]}
    try:
        sys.stdout.write(json.dumps(out, indent=2, default=str) + "\n")
        sys.stdout.flush()
    except (OSError, ValueError):
        # Verdict could not be delivered (closed pipe): never report success silently.
        try:
            devnull = os.open(os.devnull, os.O_WRONLY)
            os.dup2(devnull, sys.stdout.fileno())
        except Exception:  # noqa: BLE001
            pass
        return EXIT_UNREADABLE
    return code


if __name__ == "__main__":
    raise SystemExit(main())
