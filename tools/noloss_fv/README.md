# noloss_fv: NoLoss TLA+ Model

Formal TLA+ model (`NoLoss.tla`) for a no-loss exit floor and monotonic bound tightening under fee uncertainty.

## What this model verifies

- Unknown or unrefetched fee schedules cause normal exits to refuse (`FeeUnknownRefuses`).
- An exit is never armed below its computed net floor (`NoArmBelowFloor`).
- Once tightened, an execution bound is never loosened (`NeverLoosened`) and tightening happens at most once per quote (`TightenAtMostOnce`).

## Configs

- Passing (1): `NoLoss.cfg`
- Mutants (4): `NoLoss_mutant_*.cfg`
- Witnesses (5): `NoLoss_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_noloss_tla.py
```
