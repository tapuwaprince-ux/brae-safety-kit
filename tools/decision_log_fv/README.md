# decision_log_fv: DecisionLog TLA+ Model

Formal TLA+ model (`DecisionLog.tla`) for an append-only, hash-chained decision journal with crash recovery and projection folding.

## What this model verifies

- Two concurrent writers serialize under an exclusive lock, run startup recovery before appending, and never rewrite historical rows in place (`AppendOnly`, `AmendKeepsOriginal`).
- Hash links remain intact across crashes and lock handoffs (`Chained`), and IDs are never colliding clock readings (`IdUnique`).
- Derived projections are always a fold over committed journal rows, never written ahead of the journal (`ProjectionIsFold`).
- Capture failures never block the primary execution path (`CaptureNeverBlocks`), and sequence gaps remain visible (`GapIsVisible`).

## Configs

- Passing (1): `DecisionLog_base.cfg`
- Mutants (7): `DecisionLog_mutant_*.cfg`
- Witnesses (4): `DecisionLog_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b16_decision_tla.py
```
