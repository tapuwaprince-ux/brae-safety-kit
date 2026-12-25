# brae-safety-kit

Verifiable agent-safety infrastructure under Apache-2.0: a fail-closed stop gate, tamper-evident SHA-256 hash-chained receipts with a read-only verifier and an approval journal, and 26 TLA+ safety specifications verified against 174 mutant configs.

This repository ships safety primitives and formal verification models only. It contains no strategy weights, no token contracts, no secrets, and makes no claims about trading performance.

## Components

1. **Fail-closed stop gate** (`tools/kill_gate.py`, `tools/kill_check.py`, `tools/paths.py`)
   - `is_kill_present()` checks `KILL` and `KILL.lock` under `KIT_ROOT` (from `BRAE_SAFETY_KIT_ROOT`, defaulting to the repository root, never a home directory) plus any additional colon-separated absolute roots declared in `KILL_GATE_LEGACY_ROOTS` (empty by default).
   - Uses `os.path.lexists`, so dangling symlinks count as present.
   - Any missing, non-directory, unsearchable, or unresolvable configured root, or any `OSError`, fails closed (`True`).
   - Optional roots listed in `BRAE_SAFETY_KILL_OPTIONAL_ROOTS` are skipped only when absent (not even a dangling symlink); `KIT_ROOT` can never be optional.
   - `tools/kill_check.py` is a silent single-command CLI for shell and process callers: exit `0` = clear, `1` = kill present or failed closed, `2` = gate error or unexpected arguments. Prints nothing and never creates or removes files.

2. **SHA-256 hash-chained receipts, read-only verifier, and approval journal** (`tools/money_hash_chain.py`, `tools/config_change_journal.py`)
   - Append-only JSONL ledger chained with `sha256(prev_hash|seq|ts|canonical(payload))` starting from a 64-zero genesis hash.
   - Cross-process exclusive `flock` on a sidecar lock file, bounded `fsync` deadline, automatic torn-tail quarantine to `<journal>.quarantine~` with a chained `JOURNAL_RECOVERY` audit row, hard-link and non-local filesystem refusal, and fail-closed genesis refusal when prior booked-record evidence exists.
   - Read-only verifier (`verify_chain`, `verify_settled`, `chain_status`, `verify_only`, and CLI `--verify-only` / `verify`) takes no lock, writes nothing, and exits with stable codes: `0` OK, `1` chain FAIL (hash or `prev_hash` mismatch), `2` usage error, `3` missing, unreadable, empty, or malformed.
   - Approval journal (`tools/config_change_journal.py`) reuses the same SHA-256 hash construction to record `REQUEST`, `OUTCOME` (`APPLIED`, `REFUSED`, `FAILED`, `ABORTED_BY_RESTART`), `REFUSED`, and `ADOPT` rows with persistent single-use grant enforcement and file-digest sealing.

3. **TLA+ safety specifications and mutation verification** (`tools/*_fv/`, `tools/tests/ci/fv/PROOFS.tsv`, `tools/tests/ci/unit/_fv.py`)
   - **26 TLA+ specs** across 25 model directories (32 `.tla` files including 6 `_MC.tla` wrappers).
   - **174 mutant configs** on disk (**169 registered** in `PROOFS.tsv` as `cfg=Invariant` plus 5 temporal/action `PROPERTY` mutants checked by their per-model test suites).
   - **58 passing configs** registered in `PROOFS.tsv` (63 passing configs on disk, including 5 larger `IntentLifecycle` configs run by `test_b5_tla.py`).
   - **86 witness configs** proving positive reachability (so invariants cannot pass vacuously).
   - Fail-closed toolchain verification: a missing Java runtime, a missing `tla2tools.jar`, or a jar whose SHA-256 does not match pinned `tla2tools.jar` v1.7.4 fails the test suite instead of skipping.

## Threat Model

| Threat | Mitigation in this kit |
| --- | --- |
| Agent continues executing after an emergency stop or corrupt root | `kill_gate.py` fails closed on missing, unsearchable, non-directory, unresolvable roots, `OSError`, or dangling `KILL` / `KILL.lock` symlinks. |
| Silent tampering, truncation, or concurrent process corruption of action logs | `money_hash_chain.py` chains every row with SHA-256 under cross-process `flock`, quarantines torn crash tails, refuses hard-linked or broken chains, and verifies read-only. |
| Replayed approval tokens or crashed partial config updates | `config_change_journal.py` persists spent grant IDs across restarts, auto-closes abandoned open requests as `ABORTED_BY_RESTART`, and seals target files by SHA-256. |
| Vacuous or regressed formal models | Every TLA+ spec pairs passing configs with mutation configs (each required to violate its exact named safety invariant or temporal property) and witness configs (each required to be reachable). |
| Silent CI skips when formal verification tools are absent | `_fv.py` and every per-model test fail hard via `pytest.fail` if `java` or the SHA-256-pinned `tla2tools.jar` v1.7.4 is missing. |

## Quick Start

### 1. Create a virtual environment and install test dependencies

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install pytest==9.2.0 hypothesis==6.170.13
```

### 2. Run the fail-closed kill gate

```bash
export BRAE_SAFETY_KIT_ROOT="$(pwd)"
python3 tools/kill_check.py
echo "exit=$?"   # 0 = clear, 1 = kill present / failed closed, 2 = gate error
```

To enforce additional stop roots, set `KILL_GATE_LEGACY_ROOTS="/abs/root/one:/abs/root/two"`. To mark a configured legacy root optional when absent, list it in `BRAE_SAFETY_KILL_OPTIONAL_ROOTS`.

### 3. Verify a receipt chain (read-only)

A synthetic demo journal is included under `examples/demo_receipts_chain.jsonl` (regenerable with `python3 examples/generate_demo_journal.py`).

```bash
# Valid chain -> exit 0
python3 tools/money_hash_chain.py --verify-only --path examples/demo_receipts_chain.jsonl

# Missing journal -> exit 3
python3 tools/money_hash_chain.py --verify-only --path examples/does_not_exist.jsonl

# Tampered line -> exit 1
sed 's/"demo_action"/"tampered_action"/' examples/demo_receipts_chain.jsonl > /path/to/tampered.jsonl
python3 tools/money_hash_chain.py --verify-only --path /path/to/tampered.jsonl
```

Verify an approval journal:

```bash
python3 tools/config_change_journal.py verify --data examples/demo_approval_data
```

### 4. Run pytest and TLC model checking

Requires OpenJDK 21 (or Java 17+) and pinned `tla2tools.jar` v1.7.4:

- Release: `tla2tools.jar` v1.7.4
- Expected SHA-256: `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`

```bash
export TLA_TOOLS_JAR=/path/to/tla2tools.jar

# Registry + all 26 specs, 58 passing cfgs, 169 registered mutants, 86 witnesses
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_fv_registry.py

# Per-model TLA+ suites (covers the remaining 5 temporal/action mutants and 5 heavy passing cfgs)
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit -k "tla or fv_models"

# Kill gate conformance, CLI matrix, and Hypothesis property test
python3 -B -m pytest -q -p no:cacheprovider \
  tools/tests/ci/unit/test_kill_gate_conformance.py \
  tools/tests/ci/unit/test_b18_host_kill_check.py \
  tools/kill_gate_fv/pbt_kill_present.py

# Receipt hash chain, locking, torn-tail recovery, property tests, and approval journal
python3 -B -m pytest -q -p no:cacheprovider tests/receipts

# Full suite
python3 -B -m pytest -q -p no:cacheprovider
```

## Checked Inventory

| Metric | Count |
| --- | --- |
| TLA+ model directories (`tools/*_fv/`) | 25 |
| TLA+ specifications (`*.tla` excluding `*_MC.tla`) | 26 |
| Total `.tla` files (specs + 6 `_MC.tla` wrappers) | 32 |
| Mutant configs on disk (`*mutant*.cfg`) | 174 |
| Registered mutants in `PROOFS.tsv` | 169 |
| Temporal/action property mutants checked by per-model tests | 5 |
| Passing configs registered in `PROOFS.tsv` (total on disk) | 58 (63) |
| Witness configs registered in `PROOFS.tsv` | 86 |

## Repository Layout

```text
brae-safety-kit/
  LICENSE
  README.md
  pyproject.toml
  .github/workflows/ci.yml
  examples/
    generate_demo_journal.py
    demo_receipts_chain.jsonl
    demo_approval_data/
  tests/
    conftest.py
    test_kit_integrity.py
    receipts/
      test_approval_journal.py
      test_j3a_hash_chain_hardening.py
      test_j3a_money_hash_chain_cli.py
      test_j3g_append_lock.py
      test_j3g_tail_property.py
      test_j3g_torn_tail.py
  tools/
    paths.py
    kill_gate.py
    kill_check.py
    money_hash_chain.py
    config_change_journal.py
    *_fv/                     # 25 model directories (26 TLA+ specs, 174 mutant configs)
    tests/ci/
      timing.py
      fv/PROOFS.tsv
      unit/
        _fv.py
        test_fv_registry.py
        test_kill_gate_conformance.py
        test_b18_host_kill_check.py
        test_*_tla.py
        test_*_fv_models.py
        test_b4_balance_attest_table.py
```

## License

Apache License 2.0. See [LICENSE](LICENSE).
