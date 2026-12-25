# sleeve_fv: SleeveLimit TLA+ Model

Formal TLA+ model (`SleeveLimit.tla`) for allocation-cap enforcement with pending-order reservation and refusal-over-resizing semantics.

## What this model verifies

- Allocation limits are evaluated last, after sizing and multipliers (`LimitLast`), and account for pending commitments so no cap breach slips through (`NoBreach`).
- Over-limit requests are explicitly refused rather than silently shrunk at the door (`RefuseNotResize`).
- Unknown valuation views refuse new entry actions (`UnknownRefusesBuy`).

## Configs

- Passing (2): `SleeveLimit_enforced.cfg`, `SleeveLimit_shadow.cfg`
- Mutants (7): `SleeveLimit_mutant_*.cfg`
- Witnesses (2): `SleeveLimit_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b13sl_tla.py
```
