#!/usr/bin/env python3
"""Generate synthetic demo receipt and approval journals under examples/.

Never reads any production state. Produces a clean, deterministic-structure
SHA-256 hash-chained receipt journal and approval journal for local testing and
documentation examples.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import config_change_journal as ccj  # noqa: E402
import money_hash_chain as mhc  # noqa: E402


def generate(examples_dir: Path) -> None:
    examples_dir.mkdir(parents=True, exist_ok=True)

    # 1. Synthetic receipt chain
    receipts_path = examples_dir / "demo_receipts_chain.jsonl"
    for sidecar in (
        receipts_path,
        receipts_path.with_name(receipts_path.name + ".wlock~"),
        receipts_path.with_name(receipts_path.name + ".quarantine~"),
    ):
        if sidecar.exists():
            sidecar.unlink()

    demo_events = [
        ("DEMO_EVENT", {"action": "demo_action", "step": 1, "unit_count": 10, "status": "approved"}),
        ("DEMO_EVENT", {"action": "demo_settlement", "step": 2, "unit_count": 10, "status": "confirmed"}),
        ("DEMO_EVENT", {"action": "demo_audit_checkpoint", "step": 3, "verified": True}),
    ]
    for rtype, payload in demo_events:
        mhc.append_money_record(rtype, payload, source="demo_generator", path=receipts_path)

    # Remove transient writer lock sidecar after generation so the example dir stays clean
    wlock = receipts_path.with_name(receipts_path.name + ".wlock~")
    if wlock.exists():
        wlock.unlink()

    code, result = mhc.verify_only(receipts_path)
    if code != 0 or not result.get("ok"):
        raise SystemExit(f"Demo receipt chain failed verification: {json.dumps(result)}")

    # 2. Synthetic approval journal + sealed config
    approval_dir = examples_dir / "demo_approval_data"
    state_dir = approval_dir / "_state"
    jfile = ccj.journal_path(approval_dir)
    if jfile.exists():
        jfile.unlink()
    approval_dir.mkdir(parents=True, exist_ok=True)
    state_dir.mkdir(parents=True, exist_ok=True)

    cfg = approval_dir / "engine_config.json"
    cfg.write_text(json.dumps({"risk_dial": "cautious", "max_step": 5}, indent=2) + "\n", encoding="utf-8")

    rid = ccj.begin(
        approval_dir,
        purpose="demo_bounds_update",
        principal="demo-operator",
        nonce="demo-nonce-0001",
        paths=["policy.max_step"],
        basis_generation=0,
        lock_wait_ms=2,
        registry={"would_refuse": False},
    )
    ccj.finish(
        approval_dir,
        rid,
        "APPLIED",
        post_sha256=ccj.file_sha256(cfg),
        generation=1,
        detail="demo config update sealed",
    )

    ok, reason = ccj.chain_ok(ccj.read_rows(approval_dir))
    if not ok:
        raise SystemExit(f"Demo approval journal failed verification: {reason}")
    if ccj.seal_status(approval_dir, cfg) != "MATCH":
        raise SystemExit("Demo approval journal seal mismatch")

    print(f"Generated {receipts_path} ({result['entries']} entries, ok=True)")
    print(f"Generated {jfile} (chain_ok=True, seal=MATCH)")


if __name__ == "__main__":
    generate(Path(__file__).resolve().parent)
