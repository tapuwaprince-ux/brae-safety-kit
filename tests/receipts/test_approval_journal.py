"""Standalone tests for the SHA-256 hash-chained approval journal."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

TOOLS = Path(__file__).resolve().parents[2] / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import config_change_journal as ccj  # noqa: E402


def _write_config(data_dir: Path, content: bytes = b'{"dial": "cautious"}\n') -> Path:
    cfg = data_dir / "engine_config.json"
    cfg.parent.mkdir(parents=True, exist_ok=True)
    cfg.write_bytes(content)
    return cfg


def test_chain_ok_empty_and_multi_row(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    data_dir = tmp_path / "data"
    cfg = _write_config(data_dir)
    assert ccj.read_rows(data_dir) == []
    assert ccj.chain_ok([]) == (True, "ok")
    assert ccj.seal_status(data_dir, cfg) == "UNSEALED"

    rid = ccj.begin(
        data_dir,
        purpose="update_bounds",
        principal="operator-1",
        nonce="nonce-001",
        paths=["policy.max_step"],
        basis_generation=1,
        lock_wait_ms=12,
        registry={"would_refuse": False},
    )
    post = ccj.file_sha256(cfg)
    ccj.finish(data_dir, rid, "APPLIED", post_sha256=post, generation=2, detail="applied cleanly")

    rows = ccj.read_rows(data_dir)
    assert len(rows) == 2
    assert [r["kind"] for r in rows] == ["REQUEST", "OUTCOME"]
    assert ccj.chain_ok(rows) == (True, "ok")
    assert ccj.seal_status(data_dir, cfg) == "MATCH"

    rc = ccj.main(["verify", "--data", str(data_dir)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "journal_chain=ok" in out
    assert "seal=MATCH" in out
    assert "mode=REGISTRY_UNREADABLE" in out


def test_tamper_detected_payload_link_and_cli_exit(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    data_dir = tmp_path / "data"
    cfg = _write_config(data_dir)

    rid = ccj.begin(
        data_dir,
        purpose="tighten_cap",
        principal="operator-1",
        nonce="nonce-tamper",
        paths=["policy.cap"],
        basis_generation=0,
        lock_wait_ms=5,
        registry={},
    )
    ccj.finish(data_dir, rid, "APPLIED", post_sha256=ccj.file_sha256(cfg), generation=1)

    jfile = ccj.journal_path(data_dir)
    lines = jfile.read_text(encoding="utf-8").splitlines()
    tampered = json.loads(lines[0])
    tampered["principal"] = "attacker"
    lines[0] = json.dumps(tampered, sort_keys=True, separators=(",", ":"))
    jfile.write_text("\n".join(lines) + "\n", encoding="utf-8")

    rows = ccj.read_rows(data_dir)
    ok, reason = ccj.chain_ok(rows)
    assert ok is False
    assert "hash mismatch" in reason

    rc = ccj.main(["verify", "--data", str(data_dir)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "journal_chain=BROKEN" in out

    # Also test broken prev_hash link detection directly
    rows2 = ccj.read_rows(data_dir)
    rows2[1]["prev_hash"] = "f" * 64
    ok2, reason2 = ccj.chain_ok(rows2)
    assert ok2 is False
    assert "link broken" in reason2 or "hash mismatch" in reason2


def test_tampered_config_breaks_seal_mismatch(tmp_path: Path) -> None:
    data_dir = tmp_path / "data"
    cfg = _write_config(data_dir, b'{"dial": "cautious"}\n')
    ccj.append(data_dir, {"kind": "ADOPT", "post_sha256": ccj.file_sha256(cfg)})
    assert ccj.seal_status(data_dir, cfg) == "MATCH"

    cfg.write_bytes(b'{"dial": "bold"}\n')
    assert ccj.seal_status(data_dir, cfg) == "MISMATCH"


def test_single_use_grant_refused_and_refusal_does_not_burn(tmp_path: Path) -> None:
    data_dir = tmp_path / "data"
    cfg = _write_config(data_dir)

    # A refused presentation records no grant_id, so the nonce remains usable.
    ref_row = ccj.refusal(
        data_dir,
        purpose="update_bounds",
        principal="operator-1",
        paths=["policy.cap"],
        code="OUT_OF_BOUNDS",
    )
    assert ref_row["kind"] == "REFUSED"
    assert "grant_id" not in ref_row

    rid = ccj.begin(
        data_dir,
        purpose="update_bounds",
        principal="operator-1",
        nonce="one-time-nonce",
        paths=["policy.cap"],
        basis_generation=1,
        lock_wait_ms=3,
        registry={},
    )
    ccj.finish(data_dir, rid, "APPLIED", post_sha256=ccj.file_sha256(cfg), generation=2)

    # Re-presenting the same nonce must fail closed with GRANT_SPENT_JOURNAL.
    with pytest.raises(ccj.JournalError, match="GRANT_SPENT_JOURNAL"):
        ccj.begin(
            data_dir,
            purpose="update_bounds",
            principal="operator-1",
            nonce="one-time-nonce",
            paths=["policy.cap"],
            basis_generation=2,
            lock_wait_ms=1,
            registry={},
        )

    rows = ccj.read_rows(data_dir)
    assert ccj.chain_ok(rows) == (True, "ok")
    assert sum(1 for r in rows if r.get("kind") == "REQUEST") == 1


def test_open_request_closed_as_aborted_by_restart(tmp_path: Path) -> None:
    data_dir = tmp_path / "data"
    cfg = _write_config(data_dir)

    # First writer begins a REQUEST and crashes before writing OUTCOME.
    rid1 = ccj.begin(
        data_dir,
        purpose="first_change",
        principal="operator-1",
        nonce="nonce-crashed",
        paths=["policy.a"],
        basis_generation=1,
        lock_wait_ms=4,
        registry={},
    )
    assert ccj.open_requests(ccj.read_rows(data_dir)) == [rid1]

    # Next writer starts with a new nonce: must close rid1 as ABORTED_BY_RESTART first.
    rid2 = ccj.begin(
        data_dir,
        purpose="second_change",
        principal="operator-2",
        nonce="nonce-recovery",
        paths=["policy.b"],
        basis_generation=1,
        lock_wait_ms=7,
        registry={},
    )
    ccj.finish(data_dir, rid2, "APPLIED", post_sha256=ccj.file_sha256(cfg), generation=2)

    rows = ccj.read_rows(data_dir)
    assert [r["kind"] for r in rows] == ["REQUEST", "OUTCOME", "REQUEST", "OUTCOME"]
    assert rows[1]["request_id"] == rid1
    assert rows[1]["outcome"] == "ABORTED_BY_RESTART"
    assert rows[3]["request_id"] == rid2
    assert rows[3]["outcome"] == "APPLIED"
    assert ccj.open_requests(rows) == []
    assert ccj.chain_ok(rows) == (True, "ok")


def test_torn_tail_blocks_read_and_append(tmp_path: Path) -> None:
    data_dir = tmp_path / "data"
    _write_config(data_dir)
    ccj.refusal(data_dir, purpose="p", principal="u", paths=["a"], code="DENIED")
    jfile = ccj.journal_path(data_dir)
    with open(jfile, "ab") as fh:
        fh.write(b'{"seq":1,"kind":"REQUEST","partial')

    with pytest.raises(ccj.JournalError, match="torn"):
        ccj.read_rows(data_dir)
    with pytest.raises(ccj.JournalError, match="torn"):
        ccj.append(data_dir, {"kind": "REFUSED", "code": "X"})
