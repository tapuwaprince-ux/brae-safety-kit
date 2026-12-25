# policy_fv: PolicySurface TLA+ Model

Formal TLA+ model (`PolicySurface.tla`) for bounded configuration parameters, monotonic risk-dial fallback, and ratified writer lists.

## What this model verifies

- Resolved and written parameter values always stay within declared bounds (`ResolvedInBounds`, `WrittenInBounds`) and out-of-bound writes are refused rather than silently clamped (`NoClamp`).
- Sacred parameters remain unreachable from normal writes (`SacredUnreachable`), and writer lists are modified only via ratification (`WritersRatifyOnly`).
- Risk-dial changes follow a single path (`DialOnePath`), default to least risk when unset (`UnsetIsLeastRisk`), fall back deterministically rather than by stale memory (`FallbackNotMemory`), and audit every change (`AuditEvery`).

## Configs

- Passing (2): `PolicySurface_base.cfg`, `PolicySurface_shipped.cfg`
- Mutants (7): `PolicySurface_mutant_*.cfg`
- Witnesses (3): `PolicySurface_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b11sf_tla.py
```
