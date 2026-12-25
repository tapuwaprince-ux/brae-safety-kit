# transfer_out_fv: TransferOut TLA+ Model

Formal TLA+ model (`TransferOut.tla`) for two-actor outbound transfer authorization, rolling caps, and at-most-once broadcast.

## What this model verifies

- Outbound transfers require two distinct principals (`TwoActors`) and respect active claims (`ClaimsRespected`).
- Per-action and rolling caps are enforced at execution time without silent shrinking (`WithinAction`, `WithinRolling`, `ExactAmount`), and invalid destinations are refused before chain submission (`RefuseBeforeChain`).
- Stale arming shuts down transfer execution (`ShutMeansShut`), unknown submission outcomes hold claims rather than releasing early (`UnknownHolds`), and at most one send occurs per transfer intent (`AtMostOneSend`).

## Configs

- Passing (4): `TransferOut_base.cfg`, `TransferOut_live_base.cfg`, `TransferOut_live_solana.cfg`, `TransferOut_solana.cfg`
- Mutants (10): `TransferOut_mutant_*.cfg`
- Witnesses (6): `TransferOut_witness_*.cfg`

## Running

```bash
python3 -B -m pytest -q -p no:cacheprovider tools/tests/ci/unit/test_b8fv_tla.py
```
