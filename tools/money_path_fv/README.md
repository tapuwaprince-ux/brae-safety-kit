# money_path_fv: MoneyPath Composed TLA+ Model

Formal TLA+ model (`MoneyPath.tla`) composing the cross-component seams between kill-gate dominance, arming checks, no-loss floor enforcement, token allowance hygiene, and config write gates.

## What this model verifies

- P1 / P1b: No signing or broadcast occurs while KILL is active (`P1_NoSignUnderKill`, `P1b_NoBroadcastUnderKill`).
- P2: Normal exits never execute below cost basis or when cost basis is unknown (`P2_NoSellBelowCost`).
- P3a / P3b: Strict mode leaves zero standing allowance after abort (`P3a_NoStandingAllowance`), and reuse mode binds allowances to pinned spenders and caps (`P3b_AllowancePolicy`).
- P4: No live state write or execution proceeds without an active arming gate (`P4_NoLiveWriteWithoutArm`).

## Configs

- Passing (2): `MoneyPath_strict.cfg`, `MoneyPath_reuse.cfg`
- Mutants (12): `MoneyPath_mutant_*.cfg`
- Witnesses (7): `MoneyPath_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_fv_registry.py -k money_path_fv
```
