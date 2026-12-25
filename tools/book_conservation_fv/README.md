# book_conservation_fv: Conservation TLA+ Model

Formal TLA+ model (`BookConservation.tla`) for multi-chain balance accounting, sleeve partitioning, and reserved-claim subtraction.

## What this model verifies

- Every observed asset across chains maps to exactly one canonical sleeve (`Partition`, `TwoChainsTwoAssets`) without symbol collision across chains.
- Bucket totals conserve the independently computed valuation total whenever all inputs are fresh (`Conserved`), and trades remain value-neutral (`TradeNeutral`).
- Reserved claims sit inside cash rather than being added on top (`ClaimsInsideCash`).
- Any unread input produces an explicit unknown verdict instead of zero (`UnreadIsUnknown`).

## Configs

- Passing (1): `BookConservation_main.cfg`
- Mutants (7): `BookConservation_mutant_*.cfg`
- Witnesses (2): `BookConservation_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b10fm_tla.py
```
