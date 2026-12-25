# regime_fv: RegimeGate TLA+ Model

Formal TLA+ model (`RegimeGate.tla`) for measured-input freshness and asymmetric tighten-now / loosen-later gating.

## What this model verifies

- Entry actions require a fresh measured snapshot (`BuyNeedsMeasured`), while fallback or invented defaults are never marked as measured (`InventedNeverMeasured`, `TargetHolds`).
- Snapshot timestamps cannot precede the fetch that produced them (`SnapshotNotOlderThanFetch`).
- Risk limits tighten immediately on adverse readings and loosen only after the required confirmation window (`TightenNowLoosenLater`).
- Risk-reducing exits never block waiting on regime input (`SellNeverNeedsRegime`).

## Configs

- Passing (3): `RegimeGate_gate.cfg`, `RegimeGate_gate_ttl3.cfg`, `RegimeGate_trend.cfg`
- Mutants (7): `RegimeGate_mutant_*.cfg`
- Witnesses (1): `RegimeGate_witness_outage_recovery.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b12rg_tla.py
```
