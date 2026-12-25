# chain_parity_fv: ChainGates TLA+ Model

Formal TLA+ model (`ChainGates.tla`) for cross-chain pre-sign gate ordering, allowance hygiene, and shadow-mode parity.

## What this model verifies

- Every target chain runs pre-sign safety gates in the same order (`SameOrder`), with identical enforcement policy (`SameEnforced`).
- No approval or arming occurs before pre-sign gates pass (`NoArmBeforeGates`), and refusal leaves no standing allowance (`RefusalLeavesNothing`, temporal property `AllowanceClears`).
- Minimum-output bounds are bound into signed payload bytes (`BoundInBytes`) and fees stay within ceiling (`FeeWithinCeiling`).
- Unreadable or unparsable inputs refuse (`UnreadRefuses`) and public endpoints never enter the signing role (`NoPublicOnSignPath`).
- Shadow mode observes without refusing (`ShadowNeverRefuses`) and exit actions are not blocked by stale buy-only views (`ExitNotBlockedByView`, `SellNeedsNoBuyInput`, `SellNeverWidens`).

## Configs

- Passing (7): `ChainGates_base.cfg`, `ChainGates_base_flip.cfg`, `ChainGates_both.cfg`, `ChainGates_live_base.cfg`, `ChainGates_shadow.cfg`, `ChainGates_solana.cfg`, `ChainGates_solana_flip.cfg`
- Mutants (17 on disk, 16 invariant mutants in `PROOFS.tsv` plus 1 temporal property mutant `ChainGates_mutant_no_revoke_on_refusal__AllowanceClears.cfg`)
- Witnesses (9): `ChainGates_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b14_tla.py
```
