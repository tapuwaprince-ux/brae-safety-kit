#!/usr/bin/env python3
"""Approval and config-change journal with SHA-256 hash chaining and file sealing.

File: ``<data>/_state/config_change_journal.jsonl`` beside the config file it
records. Append-only, hash-chained with the same construction as
``tools/money_hash_chain.py`` (``GENESIS_PREV`` and ``compute_entry_hash``).

Rows (``kind``):
- ``REQUEST``  appended under an exclusive ``flock`` before the write. If the
  append fails, the write does not happen.
- ``OUTCOME``  ``APPLIED`` (with ``post_sha256``), ``REFUSED``, ``FAILED``, or
  ``ABORTED_BY_RESTART``. A ``REQUEST`` that has no ``OUTCOME`` when the next
  writer starts (the lock serializes writers, so its writer died) is closed as
  ``ABORTED_BY_RESTART``.
- ``REFUSED``  one row for a request refused before spending a grant (carries no
  grant id).
- ``ADOPT``    first-seal owner ceremony adopting the current file's sha256.

Single-use enforcement is persisted in the journal: a ``REQUEST`` whose grant id
already appears is refused across restarts.

Seal: compares the target config file's sha256 against the last ``APPLIED`` or
``ADOPT`` row's ``post_sha256`` -> ``MATCH`` / ``MISMATCH`` / ``UNSEALED``.

CLI: ``config_change_journal.py verify [--data DIR] [--mode MODE]`` prints the
``CONFIG_GATE`` health line and exits 0 when the chain verifies, 1 when broken.
"""
from __future__ import annotations

import contextlib
import fcntl
import hashlib
import json
import os
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, Iterable, Iterator, List, Optional, Tuple

TOOLS = Path(__file__).resolve().parent
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

from money_hash_chain import GENESIS_PREV, compute_entry_hash  # noqa: E402

JOURNAL_NAME = "config_change_journal.jsonl"
SCHEMA = "config-change-journal-v1"
OUTCOMES = ("APPLIED", "REFUSED", "FAILED", "ABORTED_BY_RESTART")


class JournalError(RuntimeError):
    """The journal cannot be appended or read: the write must not happen."""


def journal_path(data_dir: Path) -> Path:
    return Path(data_dir) / "_state" / JOURNAL_NAME


def grant_id(nonce: str) -> str:
    return hashlib.sha256(f"grant|{nonce}".encode("utf-8")).hexdigest()[:32]


def file_sha256(path: Path) -> Optional[str]:
    try:
        return hashlib.sha256(Path(path).read_bytes()).hexdigest()
    except FileNotFoundError:
        return None


def _now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ")


def _lease_fields(data_dir: Path) -> Dict[str, Any]:
    """Optional writer-lease metadata; null when no lease provider is configured."""
    return {"writer_epoch": None, "host_id": None}


# --------------------------------------------------------------------------- read

def _parse_lines(raw: bytes) -> Tuple[List[Dict[str, Any]], bool]:
    """(rows, torn): torn is True when the last line has no newline or will not parse."""
    rows: List[Dict[str, Any]] = []
    if not raw:
        return rows, False
    torn = not raw.endswith(b"\n")
    lines = raw.split(b"\n")
    if lines and lines[-1] == b"":
        lines.pop()
    for i, line in enumerate(lines):
        try:
            rec = json.loads(line.decode("utf-8"))
            if not isinstance(rec, dict):
                raise ValueError("not an object")
        except Exception as exc:  # noqa: BLE001
            if i == len(lines) - 1:
                return rows, True
            raise JournalError(f"journal line {i + 1} unparsable ({type(exc).__name__})") from exc
        rows.append(rec)
    return rows, torn


def read_rows(data_dir: Path) -> List[Dict[str, Any]]:
    p = journal_path(data_dir)
    try:
        raw = p.read_bytes()
    except FileNotFoundError:
        return []
    except OSError as exc:
        raise JournalError(f"journal unreadable ({type(exc).__name__})") from exc
    rows, torn = _parse_lines(raw)
    if torn:
        raise JournalError("journal tail is torn")
    return rows


def _payload(rec: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in rec.items() if k not in ("seq", "ts", "prev_hash", "entry_hash")}


def chain_ok(rows: Iterable[Dict[str, Any]]) -> Tuple[bool, str]:
    prev = GENESIS_PREV
    for i, rec in enumerate(rows):
        if rec.get("seq") != i or rec.get("prev_hash") != prev:
            return False, f"link broken at seq {i}"
        want = compute_entry_hash(prev, _payload(rec), ts=str(rec.get("ts")), seq=i)
        if rec.get("entry_hash") != want:
            return False, f"hash mismatch at seq {i}"
        prev = want
    return True, "ok"


# --------------------------------------------------------------------------- append

@contextlib.contextmanager
def _append_lock(p: Path) -> Iterator[int]:
    p.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(p), os.O_RDWR | os.O_CREAT | os.O_APPEND, 0o644)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        try:
            yield fd
        finally:
            fcntl.flock(fd, fcntl.LOCK_UN)
    finally:
        os.close(fd)


def append(data_dir: Path, record: Dict[str, Any]) -> Dict[str, Any]:
    """Append one row, chained to the last. Raises JournalError (nothing appended)."""
    p = journal_path(data_dir)
    try:
        with _append_lock(p) as fd:
            raw = p.read_bytes()
            rows, torn = _parse_lines(raw)
            if torn:
                raise JournalError("journal tail is torn: owner repair needed before any write")
            seq = len(rows)
            prev = rows[-1]["entry_hash"] if rows else GENESIS_PREV
            ts = _now()
            body = dict(record)
            body.setdefault("schema", SCHEMA)
            entry = {"seq": seq, "ts": ts, **body, "prev_hash": prev}
            entry["entry_hash"] = compute_entry_hash(prev, _payload(entry), ts=ts, seq=seq)
            line = (json.dumps(entry, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
            os.write(fd, line)
            os.fsync(fd)
            return entry
    except JournalError:
        raise
    except Exception as exc:  # noqa: BLE001
        raise JournalError(f"journal append failed ({type(exc).__name__}: {exc})") from exc


def open_requests(rows: List[Dict[str, Any]]) -> List[str]:
    closed = {r.get("request_id") for r in rows if r.get("kind") == "OUTCOME"}
    return [r["request_id"] for r in rows if r.get("kind") == "REQUEST" and r.get("request_id") not in closed]


def begin(data_dir: Path, *, purpose: str, principal: str, nonce: str, paths: List[str],
          basis_generation: int, lock_wait_ms: int, registry: Dict[str, Any]) -> str:
    """Called under the config lock, before the write. Closes requests a dead writer
    left open, refuses a grant the journal has already seen, appends REQUEST."""
    rows = read_rows(data_dir)
    for rid in open_requests(rows):
        append(data_dir, {"kind": "OUTCOME", "request_id": rid, "outcome": "ABORTED_BY_RESTART"})
    gid = grant_id(nonce)
    if any(r.get("grant_id") == gid for r in rows):
        raise JournalError("GRANT_SPENT_JOURNAL")
    rid = hashlib.sha256(f"{gid}|{_now()}".encode()).hexdigest()[:32]
    append(data_dir, {
        "kind": "REQUEST", "request_id": rid, "grant_id": gid, "purpose": purpose,
        "principal": principal, "paths": sorted(paths), "basis_generation": int(basis_generation),
        "lock_wait_ms": int(lock_wait_ms), "registry": registry, **_lease_fields(data_dir),
    })
    return rid


def refusal(data_dir: Path, *, purpose: str, principal: str, paths: List[str], code: str) -> Dict[str, Any]:
    """One row for a refused request. It carries no grant id, so a presentation the
    gate refused without spending does not burn the grant."""
    return append(data_dir, {"kind": "REFUSED", "purpose": purpose, "principal": principal,
                             "paths": sorted(paths), "code": code[:120], **_lease_fields(data_dir)})


def finish(data_dir: Path, request_id: str, outcome: str, *, post_sha256: Optional[str] = None,
           generation: Optional[int] = None, detail: str = "") -> Dict[str, Any]:
    if outcome not in OUTCOMES:
        raise ValueError(outcome)
    return append(data_dir, {"kind": "OUTCOME", "request_id": request_id, "outcome": outcome,
                             "post_sha256": post_sha256, "generation": generation, "detail": detail[:200]})


# --------------------------------------------------------------------------- seal

def seal_status(data_dir: Path, engine_config: Path) -> str:
    try:
        rows = read_rows(data_dir)
    except JournalError:
        return "MISMATCH"
    sealed = None
    for r in rows:
        if r.get("kind") == "ADOPT" or (r.get("kind") == "OUTCOME" and r.get("outcome") == "APPLIED"):
            sealed = r.get("post_sha256") or sealed
    if sealed is None:
        return "UNSEALED"
    return "MATCH" if file_sha256(engine_config) == sealed else "MISMATCH"


def health_line(data_dir: Path, engine_config: Path, *, mode: str, now: Optional[datetime] = None) -> Tuple[str, bool]:
    now = now or datetime.now(timezone.utc)
    try:
        rows = read_rows(data_dir)
        ok, _ = chain_ok(rows)
    except JournalError:
        rows, ok = [], False
    cutoff = now - timedelta(hours=24)
    would, wait_max = 0, 0
    for r in rows:
        if r.get("kind") != "REQUEST":
            continue
        try:
            ts = datetime.strptime(str(r.get("ts")), "%Y-%m-%dT%H:%M:%S.%fZ").replace(tzinfo=timezone.utc)
        except ValueError:
            continue
        if ts < cutoff:
            continue
        if (r.get("registry") or {}).get("would_refuse"):
            would += 1
        wait_max = max(wait_max, int(r.get("lock_wait_ms") or 0))
    seal = seal_status(data_dir, engine_config)
    line = (f"CONFIG_GATE mode={mode} would_refuse_24h={would} seal={seal} "
            f"journal_chain={'ok' if ok else 'BROKEN'} lock_wait_max_ms={wait_max}")
    return line, ok


def main(argv: Optional[List[str]] = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] != "verify":
        print("usage: config_change_journal.py verify [--data DIR] [--mode MODE]", file=sys.stderr)
        return 2
    if "--data" in args:
        idx = args.index("--data")
        if idx + 1 >= len(args):
            print("usage: config_change_journal.py verify [--data DIR] [--mode MODE]", file=sys.stderr)
            return 2
        data_dir = Path(args[idx + 1])
    else:
        import paths

        data_dir = paths.DATA_DIR
    if "--mode" in args:
        idx = args.index("--mode")
        if idx + 1 >= len(args):
            print("usage: config_change_journal.py verify [--data DIR] [--mode MODE]", file=sys.stderr)
            return 2
        mode = args[idx + 1]
    else:
        mode = os.environ.get("APPROVAL_JOURNAL_MODE", "REGISTRY_UNREADABLE")
    line, ok = health_line(data_dir, data_dir / "engine_config.json", mode=mode)
    print(line)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
