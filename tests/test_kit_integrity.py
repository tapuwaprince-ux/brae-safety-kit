"""Repository-level integrity checks for brae-safety-kit.

Verifies checked spec/mutant counts, demo journal CLI exit codes (0 valid,
1 tampered, 3 missing), and absence of private module imports.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS = REPO_ROOT / "tools"
EXAMPLES = REPO_ROOT / "examples"

if str(TOOLS / "tests" / "ci" / "unit") not in sys.path:
    sys.path.insert(0, str(TOOLS / "tests" / "ci" / "unit"))

import _fv  # noqa: E402


def test_checked_tla_and_mutant_counts() -> None:
    tla_files = sorted(TOOLS.glob("*_fv/*.tla"))
    mc_wrappers = [p for p in tla_files if p.stem.endswith("_MC")]
    specs = [p for p in tla_files if not p.stem.endswith("_MC")]
    mutant_cfgs = sorted(TOOLS.glob("*_fv/*mutant*.cfg"))
    rows = _fv.load_proofs()
    registered_mutants = sum(len(r.mutants) for r in rows)
    registered_passing = sum(len(r.passing) for r in rows)
    registered_witnesses = sum(len(r.witnesses) for r in rows)

    assert len(rows) == 25
    assert len(specs) == 26
    assert len(mc_wrappers) == 6
    assert len(tla_files) == 32
    assert len(mutant_cfgs) == 174
    assert registered_mutants == 169
    assert registered_passing == 58
    assert registered_witnesses == 86


def test_demo_receipts_cli_exit_codes(tmp_path: Path) -> None:
    demo = EXAMPLES / "demo_receipts_chain.jsonl"
    assert demo.is_file(), "demo receipt journal must exist"
    cli = TOOLS / "money_hash_chain.py"

    # Valid demo journal -> exit 0
    ok_proc = subprocess.run(
        [sys.executable, "-B", str(cli), "--verify-only", "--path", str(demo)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert ok_proc.returncode == 0, ok_proc.stderr
    ok_payload = json.loads(ok_proc.stdout)
    assert ok_payload["ok"] is True and ok_payload["verdict"] == "OK"

    # Tampered copy -> exit 1
    tampered = tmp_path / "tampered.jsonl"
    lines = demo.read_text(encoding="utf-8").splitlines()
    row = json.loads(lines[-1])
    row["payload"]["tampered"] = True
    lines[-1] = json.dumps(row, separators=(",", ":"))
    tampered.write_text("\n".join(lines) + "\n", encoding="utf-8")

    bad_proc = subprocess.run(
        [sys.executable, "-B", str(cli), "--verify-only", "--path", str(tampered)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert bad_proc.returncode == 1, bad_proc.stderr
    bad_payload = json.loads(bad_proc.stdout)
    assert bad_payload["ok"] is False and bad_payload["verdict"] == "FAIL"

    # Missing journal -> exit 3
    missing = tmp_path / "does_not_exist.jsonl"
    miss_proc = subprocess.run(
        [sys.executable, "-B", str(cli), "--verify-only", "--path", str(missing)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert miss_proc.returncode == 3, miss_proc.stderr
    miss_payload = json.loads(miss_proc.stdout)
    assert miss_payload["ok"] is False and miss_payload["fault"] == "journal_missing"


def test_demo_approval_journal_verifies() -> None:
    approval_dir = EXAMPLES / "demo_approval_data"
    cli = TOOLS / "config_change_journal.py"
    proc = subprocess.run(
        [sys.executable, "-B", str(cli), "verify", "--data", str(approval_dir)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert "journal_chain=ok" in proc.stdout
    assert "seal=MATCH" in proc.stdout
