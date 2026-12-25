# banking_arm_fv: ArmGate TLA+ Model

Formal TLA+ model (`ArmGate.tla`) for a two-factor execution arming gate bound to the active configuration digest.

## What this model verifies

- Entry actions never execute unless the arming state is active and bound to the current config SHA-256 digest.
- Disarming always succeeds regardless of health-check state (`DisarmAlways`).
- Stale arming state from a prior config digest reads as disarmed (`StaleArmIsOff`).
- Trim actions require both the owner flag and an active arming gate (`TrimNeedsBoth`).
- Unknown health-check status cannot satisfy arming preconditions (`ArmNeedsChecks`).

## Configs

- Passing (2): `ArmGate_model.cfg`, `ArmGate_rollback.cfg`
- Mutants (7): `ArmGate_mutant_*.cfg` (each rejected by its named safety invariant)
- Witnesses (3): `ArmGate_witness_*.cfg` (each reachable outcome verified by TLC)

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b7_arm_tla.py
```
