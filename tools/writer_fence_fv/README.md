# writer_fence_fv: WriterFence TLA+ Model

Formal TLA+ model (`WriterFence.tla`) for a three-layer single-writer fence across two hosts that share no filesystem.

## What this model verifies

- Layer 1 (allowlist): Only one host identity is authorized to sign at any time (`SignerSafe`), and host identity is bound to a durable ID rather than a mutable hostname (`IdIsNotName`).
- Layer 2 (lease): Epochs increase monotonically (`EpochMonotonic`), leases are released to a successor before handoff (`LeaseSafe`), released hosts never re-arm (`ReleasedNeverArms`), and arming state does not travel across hosts (`ArmedHere`).
- Layer 3 (accounting): Any split-brain window remains strictly bounded (`SplitBrainBounded`).

## Configs

- Passing (4): `WriterFence_full.cfg`, `WriterFence_l1_only.cfg`, `WriterFence_l2_only.cfg`, `WriterFence_l3_only.cfg`
- Mutants (9): `WriterFence_mutant_*.cfg`
- Witnesses (5): `WriterFence_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b18_fence_tla.py
```
