------------------------------- MODULE NoLoss -------------------------------
(***************************************************************************)
(* The no-loss no-loss floor on a NORMAL sell, from quote to arm.           *)
(*                                                                         *)
(* Binding spec: the specification    *)
(*   :108 fee schedule (net = min_out - network_fee_max)                   *)
(*   :109 fee unknown rule (absent fee is UNKNOWN, never 0)                *)
(*   :117 compare (ALLOW iff net >= floor x q; equality allowed)           *)
(*   :118 on-chain min-out (min_out >= ceil(floor x q + fee); else tighten *)
(*        slippage or block; every re-quote re-runs T1-T7)                 *)
(*   :206 panic callables stay outside G1                                  *)
(* Design: formal specification, row "A model that is missing".       *)
(*                                                                         *)
(* Action -> code (read only; this model edits neither module)             *)
(*   Quote        executor builds the swap: destAmount, slippage bps, the   *)
(*                gas/L1 fee read and the floor snapshot                   *)
(*   PanicSkip    base_executor / solana_executor: sell_caller_is_panic_exit*)
(*                -> clear_sell_sign(PANIC_EXEMPT); no floor check         *)
(*   RefuseFee    evaluate_authoritative_noloss: FEE_UNKNOWN (checked first)*)
(*   RefuseBasis  evaluate_authoritative_noloss: BASIS_UNKNOWN / STALE      *)
(*   Arm          evaluate_authoritative_noloss: min_out >= required -> ALLOW*)
(*   Tighten      verdict.rebuild_slippage_bps (tighten_slippage_bps), the  *)
(*                executor rebuilds the tx, re-reads gas + L1 and re-enters *)
(*                its guard with allow_tighten=False                       *)
(*   RefuseNet    NET_FEES                                                 *)
(*                                                                         *)
(* Values are small abstract integers in "USDC atoms": FloorQ is           *)
(* ceil(floor_u x q), Fee is the network fee, MinOut(d, b) is the          *)
(* aggregator min-out floor(d x (Den - b) / Den) (spec :108, Velora).       *)
(* The stage-B sign_decision that runs after an ALLOW can only refuse more, *)
(* so it cannot break any invariant here and is not modelled.              *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS
  FloorQs,   \* possible ceil(floor_u x q) values
  Fees,      \* possible network-fee values (a read that returned a number)
  Dests,     \* possible quoted destAmount values
  Bps,       \* slippage steps the executor may choose, 0 .. Den
  Den,       \* slippage denominator (10000 in code; small here)
  NoFee,     \* model value: the fee read failed (spec :109)
  NoBasis,   \* model value: basis UNKNOWN / STALE (spec :111, :110)
  MUTANT     \* "none" | "fee_zero" | "floor_first" | "tighten_twice" | "loosen"

ASSUME MUTANT \in {"none", "fee_zero", "floor_first", "tighten_twice", "loosen"}
ASSUME \A b \in Bps : b <= Den

VARIABLES phase, panic, floorq, fee, dest, bps, bps0, tightens, reason

vars == <<phase, panic, floorq, fee, dest, bps, bps0, tightens, reason>>

Max(S) == CHOOSE x \in S : \A y \in S : y <= x

MinOut(d, b) == (d * (Den - b)) \div Den

(* What the guard believes the fee is. Correct: a missing fee is not a number.
   Mutant fee_zero: a missing fee is read as 0 (the forbidden fallback). *)
FeeKnownToGuard == fee # NoFee \/ MUTANT = "fee_zero"
UsedFee == IF fee = NoFee THEN 0 ELSE fee

(* The compare. Correct: net = min_out - fee >= floor x q.
   Mutant floor_first: the floor is compared with the gross min-out before the
   fee is taken off, so the fee is never part of the comparison. *)
Cleared(b) ==
  IF MUTANT = "floor_first"
    THEN MinOut(dest, b) >= floorq
    ELSE MinOut(dest, b) >= floorq + UsedFee

(* Correct: one tighten per sell attempt (the re-entry passes allow_tighten=False). *)
TightenBudget == IF MUTANT = "tighten_twice" THEN 2 ELSE 1

(* Largest slippage strictly below the current one whose min-out clears. *)
TightenTargets == {b \in Bps : b < bps /\ Cleared(b)}

NormalGuardReady == phase = "quoted" /\ ~panic

Init ==
  /\ phase = "idle"
  /\ panic = FALSE
  /\ floorq = NoBasis
  /\ fee = NoFee
  /\ dest = 0
  /\ bps = 0
  /\ bps0 = 0
  /\ tightens = 0
  /\ reason = "none"

Quote ==
  /\ phase = "idle"
  /\ phase' = "quoted"
  /\ panic' \in BOOLEAN
  /\ floorq' \in FloorQs \cup {NoBasis}
  /\ fee' \in Fees \cup {NoFee}
  /\ dest' \in Dests
  /\ bps' \in Bps
  /\ bps0' = bps'
  /\ tightens' = 0
  /\ reason' = "none"

PanicSkip ==
  /\ phase = "quoted"
  /\ panic
  /\ phase' = "armed"
  /\ reason' = "PANIC_EXEMPT"
  /\ UNCHANGED <<panic, floorq, fee, dest, bps, bps0, tightens>>

RefuseFee ==
  /\ NormalGuardReady
  /\ ~FeeKnownToGuard
  /\ phase' = "refused"
  /\ reason' = "FEE_UNKNOWN"
  /\ UNCHANGED <<panic, floorq, fee, dest, bps, bps0, tightens>>

RefuseBasis ==
  /\ NormalGuardReady
  /\ FeeKnownToGuard
  /\ floorq = NoBasis
  /\ phase' = "refused"
  /\ reason' = "BASIS_UNKNOWN"
  /\ UNCHANGED <<panic, floorq, fee, dest, bps, bps0, tightens>>

Arm ==
  /\ NormalGuardReady
  /\ FeeKnownToGuard
  /\ floorq # NoBasis
  /\ Cleared(bps)
  /\ phase' = "armed"
  /\ reason' = "ALLOW"
  /\ UNCHANGED <<panic, floorq, fee, dest, bps, bps0, tightens>>

(* T7: tighten slippage, rebuild, re-read the fee (new gas price, new
   serialized tx, new L1 pair), and run the guard again. Mutant loosen: the
   rebuild falls back to the widest slippage instead of the tightened one. *)
Tighten ==
  /\ NormalGuardReady
  /\ FeeKnownToGuard
  /\ floorq # NoBasis
  /\ ~Cleared(bps)
  /\ tightens < TightenBudget
  /\ TightenTargets # {}
  /\ bps' = IF MUTANT = "loosen" THEN Max(Bps) ELSE Max(TightenTargets)
  /\ tightens' = tightens + 1
  /\ fee' \in Fees \cup {NoFee}
  /\ UNCHANGED <<phase, panic, floorq, dest, bps0, reason>>

RefuseNet ==
  /\ NormalGuardReady
  /\ FeeKnownToGuard
  /\ floorq # NoBasis
  /\ ~Cleared(bps)
  /\ (tightens >= TightenBudget \/ TightenTargets = {})
  /\ phase' = "refused"
  /\ reason' = "NET_FEES"
  /\ UNCHANGED <<panic, floorq, fee, dest, bps, bps0, tightens>>

Next ==
  \/ Quote
  \/ PanicSkip
  \/ RefuseFee
  \/ RefuseBasis
  \/ Arm
  \/ Tighten
  \/ RefuseNet

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety. "Armed" means the sell may be signed. *)

NormalArmed == phase = "armed" /\ ~panic

TypeOK ==
  /\ phase \in {"idle", "quoted", "armed", "refused"}
  /\ panic \in BOOLEAN
  /\ floorq \in FloorQs \cup {NoBasis}
  /\ fee \in Fees \cup {NoFee}
  /\ bps \in Bps \cup {0}
  /\ tightens \in 0..2

(* No armed NORMAL sell below the floor: the armed min-out pays the floor
   after the fee (spec :117, :118). *)
NoArmBelowFloor ==
  (NormalArmed /\ fee # NoFee /\ floorq # NoBasis) => MinOut(dest, bps) >= floorq + fee

(* A missing fee refuses (spec :109, :143). *)
FeeUnknownRefuses == NormalArmed => fee # NoFee

(* An unknown basis refuses (spec :111, :137). *)
BasisUnknownRefuses == NormalArmed => floorq # NoBasis

(* The tolerance is tightened at most once ... *)
TightenAtMostOnce == tightens <= 1

(* ... and never loosened. *)
NeverLoosened == bps <= bps0

-----------------------------------------------------------------------------
(* Witnesses: each must be VIOLATED (the condition is reachable). *)

W_normal_allow == ~NormalArmed
W_tighten_then_allow == ~(NormalArmed /\ tightens = 1)
W_refetch_fee_refuses == ~(phase = "refused" /\ tightens = 1 /\ reason = "FEE_UNKNOWN")
W_panic_skip == ~(phase = "armed" /\ panic /\ fee = NoFee /\ floorq = NoBasis)
W_net_refuses == ~(phase = "refused" /\ reason = "NET_FEES")
=============================================================================
