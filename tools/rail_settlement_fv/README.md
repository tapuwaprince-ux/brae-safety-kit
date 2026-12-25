# rail_settlement_fv: RailSettlement TLA+ Model

Formal TLA+ model (`RailSettlement.tla`) for two-rail settlement accounting at a single shared unit price with strict freshness and fee-accrual rules.

## What this model verifies

- Both rails settle at a single shared unit price (`UnitPriceOne`) with no dilution (`NoDilution`) and net value conservation (`ConservedNet`).
- Pending subscription cash is excluded from active valuation (`PendingNotBook`) and settlement runs only on fresh attestations (`FreshOnly`).
- Redemptions stay within free cash without forcing asset sales (`RedeemWithinCash`), fees accrue only from realized accrual rather than unrealized marks (`FeeFromAccrual`, `ZeroRateZeroFee`), and each settlement executes at most once (`SettleOnce`).

The `.cfg` files in this directory are generated deterministically by `gen_cfgs.py`, and `test_b19_tla.py` asserts that every checked-in config matches `gen_cfgs.py`'s output.

## Configs

- Passing (2): `RailSettlement_zero.cfg`, `RailSettlement_rates.cfg`
- Mutants (11): `RailSettlement_mutant_*.cfg`
- Witnesses (4): `RailSettlement_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b19_tla.py
```
