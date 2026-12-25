# intent_lifecycle_fv: IntentLifecycle TLA+ Model

Formal TLA+ model (`IntentLifecycle.tla`) for an at-most-once execution intent state machine across process crashes, duplicate module instances, and asynchronous chain finality.

## What this model verifies

- At most one submission attempt occurs per intent, even across concurrent module copies or unknown submission outcomes (`OneAttempt`, `OneAttemptAcrossCopies`).
- Signing never happens before arming (`ArmBeforeSign`) and live mode never silently degrades to paper mode when live dependencies are offline (`LiveNeverPapers`).
- Final booking happens at most once upon confirmation (`BookOnce`, `Accounted`), with no nonce gaps (`NoGap`) and no premature abort while a transaction is still pending (`NoFalseAbort`, `NoAbortWhilePending`).

## Configs

- Passing (13 total: 8 in `PROOFS.tsv` plus 5 larger configs verified by `test_b5_tla.py`)
- Mutants (14): `IntentLifecycle_mutant_*.cfg`
- Witnesses (9): `IntentLifecycle_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b5_tla.py
```
