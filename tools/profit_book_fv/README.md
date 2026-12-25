# profit_book_fv: TrimBook TLA+ Model

Formal TLA+ model (`TrimBook.tla`) for a reservation and settlement ledger with idempotent keys, crash recovery, and projection folding.

## What this model verifies

- Credits are recorded only upon confirmed settlement (`CreditIffConfirmed`) and each key is booked at most once (`OncePerKey`).
- Debits respect active reservations and conserve balance across credits, debits, and releases (`NoOverspend`, `Conserved`).
- Projections are derived strictly by folding the committed log (`ProjectionIsFold`).
- Liveness and action properties verify that reservations close, credits settle, read queries do not debit, and shadow mode never credits.

## Configs

- Passing (4): `TrimBook_safety.cfg`, `TrimBook_safety_shadow.cfg`, `TrimBook_safety_tokens.cfg`, `TrimBook_live.cfg`
- Mutants (8 on disk: 5 invariant mutants in `PROOFS.tsv` plus 3 action/temporal property mutants `TrimBook_mutant_get_debits.cfg`, `TrimBook_mutant_no_release.cfg`, `TrimBook_mutant_shadow_credits.cfg`)
- Witnesses (5): `TrimBook_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b6_tla.py
```
