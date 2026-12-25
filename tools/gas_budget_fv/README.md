# gas_budget_fv: GasBudget TLA+ Model

Formal TLA+ model (`GasBudget.tla`) for atomic gas-refill budget reservation, single-send signing, and settlement accounting.

## What this model verifies

- Every gas refill reserves budget atomically before signing (`NoUnreservedSign`) so reserved plus spent never exceeds the period cap.
- Settlement books the actual spend filled on-chain or releases the reservation on abort, exactly once (`SpendIsFill`).
- Under fairness, every opened reservation eventually closes cleanly (`GasBudget_live.cfg`).
- Gas refill actions stay independent of buy-arming state.

## Configs

- Passing (2): `GasBudget_safety.cfg`, `GasBudget_live.cfg`
- Mutants (3 on disk, 2 invariant mutants in `PROOFS.tsv` plus 1 temporal property mutant `GasBudget_mutant_abort_keeps_reservation.cfg`)
- Witnesses (1): `GasBudget_witness_refill_buys_off.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b7_gas_tla.py
```
