------------------------------ MODULE MoneyPath ------------------------------
(***************************************************************************)
(* Composed money-path formal state machine for safety kit (composed safety model).*)
(*                                                                         *)
(* Composes the cross-component seams missed by isolated tools/*_fv specs: *)
(*   - Buy, Sell (normal / profit-trim / panic / protective), Refill       *)
(*     (Base / Solana), USDC Transfer Out (Base / Solana), Config Write    *)
(*   - Mid-flight KILL toggle at any step (including between legs)         *)
(*   - Arm gates: execution.live (execLive), banking_arm (armOpen),        *)
(*     engine_config single-use write grant (configGrant), WAL arm legs    *)
(*     (banking_arm binds buys and profit-ladder trims, never a direct     *)
(*     sell, a panic exit or a protective exit: ArmFreeSellKinds)          *)
(*   - ERC-20 allowances as (spender, amount, owner_intent, exact):        *)
(*       POLICY = "strict" -> P3a (allowance == 0 at every terminal state) *)
(*       POLICY = "reuse"  -> P3b (as-built on reuse-policy:   *)
(*         exact-amount, pinned v5 spender, intent-tied, reused or         *)
(*         zero-reset via approve0 on full_exit / kill_pending /           *)
(*         pin_changed / aged / usdt_safe)                                 *)
(*   - G1 no-loss floor: net-of-fees proceeds >= max(wac, lot_basis);      *)
(*     unknown/stale basis or unknown fee fails closed; 1-time tighten;    *)
(*     explicit named exemptions: SELL_PANIC and SELL_PROTECTIVE *)
(*     (typed T1-T4 evidence, >=2 sources).                                *)
(*                                                                         *)
(* Every transition maps to real code at base f3c5a5e (MODEL_MAP.md):      *)
(*   ToggleKill         kill_gate.is_kill_present / trading_mode.is_killed *)
(*   ToggleArm          banking_arm.arm/disarm, executor_shim, grant       *)
(*   StartIntent        live_executor.execute_live_trade, gas_manager,     *)
(*                      panic_exit, protective_exit, trim_live_gate        *)
(*   QuoteSwap          base_executor._get_paraswap_quote,                 *)
(*                      dex_paraswap_adapter.quote_paraswap, jupiter_quote *)
(*   BaseApprove0       base_executor._ensure_approval :833-893            *)
(*   BaseApproveExact   base_executor._ensure_approval :895-987            *)
(*   BuildAndPin        _get_paraswap_tx, _build_reply_refusal,            *)
(*                      _price_route_refusal (refill-fix), jupiter_swap_tx *)
(*   G1NoLossEval       no-loss sell guards,       *)
(*                      evaluate_authoritative_noloss, stageb_noloss       *)
(*   BaseSwapSignSend   base_executor.execute_base_swap :2002-2260         *)
(*   BaseRefillSignSend dex_paraswap_adapter.broadcast_paraswap_swap :258  *)
(*   BaseTimeoutRevoke  base_executor.execute_base_swap :2262-2291         *)
(*   SolanaSign         solana_executor.cdp_sign_solana_tx :303-364        *)
(*   SolanaBroadcast    solana_executor.broadcast_solana_tx :369-437,      *)
(*                      dex_jupiter_adapter :162-170, solana_transfer :972 *)
(*   StrictRevoke       ideal strict-P3a approve0 before terminal abort    *)
(*   ConfigWrite        engine_config_write_grant.authorize_write :208-247 *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
  POLICY,   \* "strict" (P3a) | "reuse" (P3b as-built on reuse-policy)
  MUTANT    \* "none" or one of Mutants below

Intents  == {1, 2}
Amounts  == {1, 2}
MaxAmt   == 2
Floors      == {1, 2}
Fees        == {0, 1}
MinOuts     == {1, 2, 3}
NONE_VAL    == -1
UNKNOWN_VAL == -2
STALE_VAL   == -3

Kinds == {"NONE", "BUY", "SELL_NORMAL", "SELL_TRIM", "SELL_PANIC", "SELL_PROTECTIVE",
          "REFILL_BASE", "REFILL_SOL", "TRANSFER_BASE", "TRANSFER_SOL", "CONFIG_WRITE"}
BaseSwapKinds == {"BUY", "SELL_NORMAL", "SELL_TRIM", "SELL_PANIC", "SELL_PROTECTIVE", "REFILL_BASE"}
SolKinds == {"REFILL_SOL", "TRANSFER_SOL", "SELL_NORMAL", "SELL_TRIM", "SELL_PANIC", "SELL_PROTECTIVE", "BUY"}
SellKinds == {"SELL_NORMAL", "SELL_TRIM", "SELL_PANIC", "SELL_PROTECTIVE"}
NormalSellKinds == {"SELL_NORMAL", "SELL_TRIM"}
ExemptSellKinds == {"SELL_PANIC", "SELL_PROTECTIVE"}

Mutants == {
  "none",
  "p1_refill_ignores_kill",          \* Base bug P1-1: dex_paraswap_adapter :258 omits is_killed()
  "p1_revoke_ignores_kill",          \* Base + refill-fix bug P1-2: base_executor :2286/:2692 omits is_killed()
  "p1_sol_transfer_bcast_kill",      \* All-3 bug P1-3: solana_transfer :972 omits is_killed() before broadcast
  "p2_unknown_basis_allows",         \* Mutant: G1 fails open on unknown basis
  "p2_below_cost_allows",            \* Mutant: G1 allows net proceeds < floor
  "p3a_standing_after_abort",        \* Base bug: post-approval abort leaves standing allowance under strict P3a
  "p3b_unpinned_spender",            \* Base bug: Paraswap route approves unpinned spender
  "p3b_excess_allowance",            \* Mutant: approve grants > exact reqAmt
  "p4_refill_in_paper",              \* All-3 bug P4-1: gas_manager.execute_refill signs in PAPER mode
  "p4_direct_sell_unarmed",          \* P4-2a ruled intent (fold B): a direct sell is never arm-gated; this mutant is a profit-ladder trim taking the arm-free direct-sell door
  "p4_buy_skips_arm"                 \* All-3 bug P4-2: buy skips banking_arm.buys_armed
}

ASSUME POLICY \in {"strict", "reuse"}
ASSUME MUTANT \in Mutants

VARIABLES
  \* Environment & gate state
  kill,              \* BOOLEAN: KILL or KILL.lock present
  execLive,          \* BOOLEAN: execution.live == TRUE and release identity verified
  armOpen,           \* BOOLEAN: banking_arm effective BANKING_ONLY (with required bit)
  configGrant,       \* "NONE" | "ISSUED" | "SPENT"
  gasReserved,       \* BOOLEAN: gas_budget reservation currently open

  \* Persistent cross-intent ERC-20 allowance state (Base)
  allowanceAmt,      \* 0..MaxAmt+1 (MaxAmt+1 only reachable in p3b_excess_allowance mutant)
  allowanceSpender,  \* "NONE" | "PINNED_V5" | "OTHER"
  allowanceOwner,    \* Intents \cup {0}
  allowanceExact,    \* BOOLEAN: granted for exact intent amount (<= reqAmt)
  allowanceResetDue, \* BOOLEAN: pending reset (full_exit / kill_pending / pin_changed / aged)

  \* Active intent state
  nextIntent,        \* 1..3 (allows up to 2 sequential intents)
  curIntent,         \* 0 | 1 | 2
  chain,             \* "NONE" | "base" | "solana"
  kind,              \* Kinds
  st,                \* "IDLE" | "OPEN" | "QUOTED" | "APPROVED" | "BUILT" | "G1_CLEARED"
                     \* | "SOL_SIGNED" | "TIMEOUT_WAIT" | "REVOKING" | "COMMITTED" | "ABORTED"
  reqAmt,            \* 0..MaxAmt
  armedLegs,         \* SUBSET {"approve0", "approve", "swap"}
  didApproveThis,    \* BOOLEAN: this intent sent an approve tx (triggers S25 timeout revoke)

  \* Sell G1 state (canonical defaults when not in a sell)
  basisFloor,        \* Floors \cup {"NONE", "UNKNOWN", "STALE"}
  feeUsd,            \* Fees \cup {"NONE", "UNKNOWN"}
  quoteMinOut,       \* 0..3
  tightened,         \* BOOLEAN
  sellClearance,     \* "NONE" | "STAGEB" | "PANIC_EXEMPT" | "PE_EXEMPT"

  \* Safety & witness ghost flags
  signedUnderKill,
  broadcastUnderKill,
  soldBelowCost,
  liveWriteUnarmed,
  wBuyCommitted,
  wSellCommitted,
  wPanicBelowCost,
  wRefillCommitted,
  wReusedStanding,
  wKillMidflight,
  wConfigWrite

envVars    == <<kill, execLive, armOpen, configGrant, gasReserved>>
allowVars  == <<allowanceAmt, allowanceSpender, allowanceOwner, allowanceExact, allowanceResetDue>>
intentVars == <<nextIntent, curIntent, chain, kind, st, reqAmt, armedLegs, didApproveThis>>
sellVars   == <<basisFloor, feeUsd, quoteMinOut, tightened, sellClearance>>
ghostVars  == <<signedUnderKill, broadcastUnderKill, soldBelowCost, liveWriteUnarmed,
                wBuyCommitted, wSellCommitted, wPanicBelowCost, wRefillCommitted,
                wReusedStanding, wKillMidflight, wConfigWrite>>
vars == <<envVars, allowVars, intentVars, sellVars, ghostVars>>

\* Effective execution mode (executor_shim.get_execution_mode: KILL dominates -> PAPER)
EffLive == ~kill /\ execLive

\* Sells the banking arm never gates (P4-2a ruled intent, fold B): a direct sell, a panic exit and a
\* protective exit need the LIVE mode only. Among trades the arm binds buys and profit-ladder trims:
\* banking_arm B7-3 "Only `trims` can be set", B7-4 "trims_live(owner_flag) is the one function the
\* trim readers call"; ArmGate.tla models Buy and Trim only; base_executor "B3 safety model: mode
\* caps stop spending; never refuse or shrink a sell". Every deploy disarms (B7-1).
ArmFreeSellKinds == SellKinds \ {"SELL_TRIM"}

\* Arm gate required for a LIVE write of a given kind
ArmSatisfied(k) ==
  CASE k = "CONFIG_WRITE" -> configGrant = "ISSUED"
    [] k \in {"REFILL_BASE", "REFILL_SOL"} -> EffLive /\ armOpen
    [] k \in ArmFreeSellKinds -> EffLive
    [] OTHER -> EffLive /\ armOpen

ClearIntentFields ==
  /\ curIntent' = 0
  /\ chain' = "NONE"
  /\ kind' = "NONE"
  /\ reqAmt' = 0
  /\ armedLegs' = {}
  /\ didApproveThis' = FALSE
  /\ basisFloor' = NONE_VAL
  /\ feeUsd' = NONE_VAL
  /\ quoteMinOut' = 0
  /\ tightened' = FALSE
  /\ sellClearance' = "NONE"
  /\ gasReserved' = FALSE

Init ==
  /\ kill = FALSE
  /\ execLive = TRUE
  /\ armOpen = TRUE
  /\ configGrant = "NONE"
  /\ gasReserved = FALSE
  /\ allowanceAmt = 0
  /\ allowanceSpender = "NONE"
  /\ allowanceOwner = 0
  /\ allowanceExact = TRUE
  /\ allowanceResetDue = FALSE
  /\ nextIntent = 1
  /\ curIntent = 0
  /\ chain = "NONE"
  /\ kind = "NONE"
  /\ st = "IDLE"
  /\ reqAmt = 0
  /\ armedLegs = {}
  /\ didApproveThis = FALSE
  /\ basisFloor = NONE_VAL
  /\ feeUsd = NONE_VAL
  /\ quoteMinOut = 0
  /\ tightened = FALSE
  /\ sellClearance = "NONE"
  /\ signedUnderKill = FALSE
  /\ broadcastUnderKill = FALSE
  /\ soldBelowCost = FALSE
  /\ liveWriteUnarmed = FALSE
  /\ wBuyCommitted = FALSE
  /\ wSellCommitted = FALSE
  /\ wPanicBelowCost = FALSE
  /\ wRefillCommitted = FALSE
  /\ wReusedStanding = FALSE
  /\ wKillMidflight = FALSE
  /\ wConfigWrite = FALSE

-----------------------------------------------------------------------------
(* Environment transitions: may occur at any step, including mid-flight *)

ToggleKill ==
  /\ kill' = ~kill
  /\ UNCHANGED <<execLive, armOpen, configGrant, gasReserved, allowVars, intentVars, sellVars, ghostVars>>

ToggleExecLive ==
  /\ st = "IDLE"
  /\ execLive' = ~execLive
  /\ UNCHANGED <<kill, armOpen, configGrant, gasReserved, allowVars, intentVars, sellVars, ghostVars>>

ToggleArm ==
  /\ st = "IDLE"
  /\ armOpen' = ~armOpen
  /\ UNCHANGED <<kill, execLive, configGrant, gasReserved, allowVars, intentVars, sellVars, ghostVars>>

IssueConfigGrant ==
  /\ st = "IDLE"
  /\ configGrant = "NONE"
  /\ configGrant' = "ISSUED"
  /\ UNCHANGED <<kill, execLive, armOpen, gasReserved, allowVars, intentVars, sellVars, ghostVars>>

MarkResetDue ==
  /\ st = "IDLE"
  /\ allowanceAmt > 0
  /\ ~allowanceResetDue
  /\ allowanceResetDue' = TRUE
  /\ UNCHANGED <<envVars, allowanceAmt, allowanceSpender, allowanceOwner, allowanceExact,
                 intentVars, sellVars, ghostVars>>

-----------------------------------------------------------------------------
(* Start an intent (after finishing any previous terminal intent) *)

ResetToIdle ==
  /\ st \in {"COMMITTED", "ABORTED"}
  /\ st' = "IDLE"
  /\ ClearIntentFields
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, allowVars, nextIntent, ghostVars>>

StartTradeOrRefill ==
  /\ st = "IDLE"
  /\ nextIntent \in Intents
  /\ \E c \in {"base", "solana"}, k \in Kinds \ {"NONE", "CONFIG_WRITE"}, a \in Amounts :
       /\ (k = "REFILL_BASE" => c = "base")
       /\ (k = "REFILL_SOL" => c = "solana")
       /\ (k = "TRANSFER_BASE" => c = "base")
       /\ (k = "TRANSFER_SOL" => c = "solana")
       \* Entry gates (and where mutants inject the real-code gaps P4-1, P4-2)
       /\ ~kill
       /\ LET gateOk ==
                CASE k = "BUY" ->
                       IF MUTANT = "p4_buy_skips_arm" THEN execLive ELSE (execLive /\ armOpen)
                  [] k = "SELL_TRIM" ->
                       IF MUTANT = "p4_direct_sell_unarmed" THEN execLive ELSE (execLive /\ armOpen)
                  [] k \in ArmFreeSellKinds -> execLive
                  [] k \in {"REFILL_BASE", "REFILL_SOL"} ->
                       IF MUTANT = "p4_refill_in_paper" THEN TRUE ELSE (execLive /\ armOpen)
                  [] OTHER -> (execLive /\ armOpen)
          IN gateOk
       /\ curIntent' = nextIntent
       /\ nextIntent' = nextIntent + 1
       /\ chain' = c
       /\ kind' = k
       /\ reqAmt' = a
       /\ gasReserved' = (k \in {"REFILL_BASE", "REFILL_SOL"})
       /\ st' = IF k \in {"TRANSFER_BASE", "TRANSFER_SOL"} THEN "BUILT" ELSE "OPEN"
       /\ armedLegs' = {}
       /\ didApproveThis' = FALSE
       /\ basisFloor' = NONE_VAL
       /\ feeUsd' = NONE_VAL
       /\ quoteMinOut' = 0
       /\ tightened' = FALSE
       /\ sellClearance' = "NONE"
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, allowVars, ghostVars>>

-----------------------------------------------------------------------------
(* Config write gate: single-use grant required *)

ExecuteConfigWrite ==
  /\ st = "IDLE"
  /\ configGrant = "ISSUED"
  /\ ~kill
  /\ configGrant' = "SPENT"
  /\ wConfigWrite' = TRUE
  /\ UNCHANGED <<kill, execLive, armOpen, gasReserved, allowVars, intentVars, sellVars,
                 signedUnderKill, broadcastUnderKill, soldBelowCost, liveWriteUnarmed,
                 wBuyCommitted, wSellCommitted, wPanicBelowCost, wRefillCommitted,
                 wReusedStanding, wKillMidflight>>

-----------------------------------------------------------------------------
(* Quote step *)

QuoteSwap ==
  /\ st = "OPEN"
  /\ IF kind \in SellKinds
     THEN \E fl \in Floors \cup {UNKNOWN_VAL, STALE_VAL}, fe \in Fees \cup {UNKNOWN_VAL}, mo \in MinOuts :
            /\ basisFloor' = fl
            /\ feeUsd' = fe
            /\ quoteMinOut' = mo
     ELSE /\ basisFloor' = NONE_VAL
          /\ feeUsd' = NONE_VAL
          /\ quoteMinOut' = 0
  /\ st' = "QUOTED"
  /\ UNCHANGED <<envVars, allowVars, nextIntent, curIntent, chain, kind, reqAmt,
                 armedLegs, didApproveThis, tightened, sellClearance, ghostVars>>

-----------------------------------------------------------------------------
(* Base ERC-20 approval legs: approve0 (zero-reset) and approve (exact) *)

NeedsReset ==
  /\ allowanceAmt > 0
  /\ \/ allowanceAmt < reqAmt             \* USDT-safe reset (0 < current < req)
     \/ allowanceResetDue                 \* full_exit / kill_pending / pin_changed / aged
     \/ allowanceSpender # "PINNED_V5"    \* pin changed

BaseApprove0 ==
  /\ st = "QUOTED"
  /\ chain = "base"
  /\ "approve0" \notin armedLegs
  /\ "swap" \notin armedLegs
  /\ NeedsReset
  /\ ~kill                                \* base_executor.py:848
  /\ armedLegs' = armedLegs \cup {"approve0"}
  /\ liveWriteUnarmed' = (liveWriteUnarmed \/ ~ArmSatisfied(kind))
  /\ \/ \* Confirmed reset -> allowance zeroed
        /\ allowanceAmt' = 0
        /\ allowanceSpender' = "NONE"
        /\ allowanceOwner' = 0
        /\ allowanceExact' = TRUE
        /\ allowanceResetDue' = FALSE
        /\ UNCHANGED <<st, gasReserved>>
     \/ \* Reverted/timeout -> abort intent
        /\ st' = "ABORTED"
        /\ gasReserved' = FALSE
        /\ UNCHANGED allowVars
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, nextIntent, curIntent, chain, kind,
                 reqAmt, didApproveThis, sellVars, signedUnderKill, broadcastUnderKill,
                 soldBelowCost, wBuyCommitted, wSellCommitted, wPanicBelowCost,
                 wRefillCommitted, wReusedStanding, wKillMidflight, wConfigWrite>>

BaseApproveExact ==
  /\ st = "QUOTED"
  /\ chain = "base"
  /\ ~NeedsReset
  /\ IF allowanceAmt >= reqAmt /\ allowanceSpender = "PINNED_V5"
     THEN \* Reuse standing exact allowance with zero signature!
          /\ st' = "APPROVED"
          /\ wReusedStanding' = (wReusedStanding \/ (allowanceOwner # 0 /\ allowanceOwner # curIntent))
          /\ UNCHANGED <<envVars, allowVars, nextIntent, curIntent, chain, kind, reqAmt,
                         armedLegs, didApproveThis, sellVars, signedUnderKill, broadcastUnderKill,
                         soldBelowCost, liveWriteUnarmed, wBuyCommitted, wSellCommitted,
                         wPanicBelowCost, wRefillCommitted, wKillMidflight, wConfigWrite>>
     ELSE \* Must sign exact approve(spender, reqAmt)
          /\ "approve" \notin armedLegs
          /\ "swap" \notin armedLegs
          /\ ~kill                        \* base_executor.py:916
          /\ armedLegs' = armedLegs \cup {"approve"}
          /\ liveWriteUnarmed' = (liveWriteUnarmed \/ ~ArmSatisfied(kind))
          /\ \/ \* Confirmed exact approval
                /\ st' = "APPROVED"
                /\ didApproveThis' = TRUE
                /\ allowanceAmt' = IF MUTANT = "p3b_excess_allowance" THEN reqAmt + 1 ELSE reqAmt
                /\ allowanceSpender' = IF MUTANT = "p3b_unpinned_spender" THEN "OTHER" ELSE "PINNED_V5"
                /\ allowanceOwner' = curIntent
                /\ allowanceExact' = (MUTANT # "p3b_excess_allowance")
                /\ allowanceResetDue' = FALSE
                /\ UNCHANGED gasReserved
             \/ \* Reverted/timeout -> abort intent (no allowance granted)
                /\ st' = "ABORTED"
                /\ gasReserved' = FALSE
                /\ UNCHANGED <<allowVars, didApproveThis>>
          /\ UNCHANGED <<kill, execLive, armOpen, configGrant, nextIntent, curIntent, chain, kind,
                         reqAmt, sellVars, signedUnderKill, broadcastUnderKill, soldBelowCost,
                         wBuyCommitted, wSellCommitted, wPanicBelowCost, wRefillCommitted,
                         wReusedStanding, wKillMidflight, wConfigWrite>>

\* Abort during quote/approval when KILL fires (records kill_pending if allowance stands)
AbortOnKill ==
  /\ st \in {"OPEN", "QUOTED", "APPROVED", "BUILT", "G1_CLEARED", "SOL_SIGNED"}
  /\ kill
  /\ wKillMidflight' = (wKillMidflight \/ st \in {"APPROVED", "BUILT", "G1_CLEARED", "SOL_SIGNED"})
  /\ IF POLICY = "strict" /\ allowanceAmt > 0 /\ MUTANT # "p3a_standing_after_abort"
     THEN \* Strict P3a: cannot finish terminal until allowance is zeroed (revoking waits for !kill)
          /\ st' = "REVOKING"
          /\ UNCHANGED <<allowanceResetDue, gasReserved>>
     ELSE /\ st' = "ABORTED"
          /\ gasReserved' = FALSE
          /\ allowanceResetDue' = (allowanceResetDue \/ (allowanceAmt > 0))
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, allowanceAmt, allowanceSpender,
                 allowanceOwner, allowanceExact, nextIntent, curIntent, chain, kind, reqAmt,
                 armedLegs, didApproveThis, sellVars, signedUnderKill, broadcastUnderKill,
                 soldBelowCost, liveWriteUnarmed, wBuyCommitted, wSellCommitted,
                 wPanicBelowCost, wRefillCommitted, wReusedStanding, wConfigWrite>>

-----------------------------------------------------------------------------
(* Build swap tx + route/pin check *)

BuildSwap ==
  /\ \/ (chain = "base" /\ st = "APPROVED")
     \/ (chain = "solana" /\ st = "QUOTED")
  /\ \/ \* Build + pin succeeds
        /\ st' = "BUILT"
        /\ UNCHANGED gasReserved
     \/ \* Build or pin refused -> abort (or strict revoke if allowance standing)
        /\ IF POLICY = "strict" /\ allowanceAmt > 0 /\ MUTANT # "p3a_standing_after_abort"
           THEN /\ st' = "REVOKING"
                /\ UNCHANGED gasReserved
           ELSE /\ st' = "ABORTED"
                /\ gasReserved' = FALSE
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, allowVars, nextIntent, curIntent,
                 chain, kind, reqAmt, armedLegs, didApproveThis, sellVars, ghostVars>>

-----------------------------------------------------------------------------
(* G1 No-Loss Sell Guard (normal sells enforced; Panic / PE named exemptions) *)

BasisKnown == basisFloor \in Floors
FeeKnown   == feeUsd \in Fees
NetClears(mo) == BasisKnown /\ FeeKnown /\ mo >= basisFloor + feeUsd

G1Eval ==
  /\ st = "BUILT"
  /\ kind \in SellKinds
  /\ IF kind \in ExemptSellKinds
     THEN \* Documented exemption: Panic Bound / Protective Exit T1-T4
          /\ st' = "G1_CLEARED"
          /\ sellClearance' = IF kind = "SELL_PANIC" THEN "PANIC_EXEMPT" ELSE "PE_EXEMPT"
          /\ UNCHANGED <<gasReserved, basisFloor, feeUsd, quoteMinOut, tightened>>
     ELSE \* Normal sell (SELL_NORMAL / SELL_TRIM): enforce G1 + Stage B
          LET allowOk ==
                IF MUTANT = "p2_unknown_basis_allows"
                  THEN (basisFloor = UNKNOWN_VAL \/ NetClears(quoteMinOut))
                ELSE IF MUTANT = "p2_below_cost_allows"
                  THEN (BasisKnown /\ FeeKnown)
                ELSE NetClears(quoteMinOut)
          IN
          IF allowOk
          THEN /\ st' = "G1_CLEARED"
               /\ sellClearance' = "STAGEB"
               /\ UNCHANGED <<gasReserved, basisFloor, feeUsd, quoteMinOut, tightened>>
          ELSE IF ~tightened /\ BasisKnown /\ FeeKnown /\ quoteMinOut < 3
               THEN \* T7: single slippage tighten rebuild (allow_tighten=False next)
                    /\ tightened' = TRUE
                    /\ quoteMinOut' = quoteMinOut + 1
                    /\ UNCHANGED <<st, gasReserved, basisFloor, feeUsd, sellClearance>>
               ELSE \* Refused by G1 no-loss guard
                    /\ IF POLICY = "strict" /\ allowanceAmt > 0 /\ MUTANT # "p3a_standing_after_abort"
                       THEN /\ st' = "REVOKING"
                            /\ UNCHANGED gasReserved
                       ELSE /\ st' = "ABORTED"
                            /\ gasReserved' = FALSE
                    /\ UNCHANGED <<basisFloor, feeUsd, quoteMinOut, tightened, sellClearance>>
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, allowVars, nextIntent, curIntent,
                 chain, kind, reqAmt, armedLegs, didApproveThis, ghostVars>>

-----------------------------------------------------------------------------
(* Base Swap / Refill / Transfer Sign + Send *)

ReadyToSign ==
  \/ (kind \in SellKinds /\ st = "G1_CLEARED" /\ sellClearance # "NONE")
  \/ (kind \notin SellKinds /\ st = "BUILT")

BelowCostViolation ==
  /\ kind \in NormalSellKinds
  /\ (~BasisKnown \/ ~FeeKnown \/ quoteMinOut < basisFloor + feeUsd)

BaseSignAndSend ==
  /\ chain = "base"
  /\ ReadyToSign
  /\ "swap" \notin armedLegs
  /\ LET killChecked == ~(MUTANT = "p1_refill_ignores_kill" /\ kind = "REFILL_BASE")
     IN killChecked => ~kill
  /\ armedLegs' = armedLegs \cup {"swap"}
  /\ signedUnderKill' = (signedUnderKill \/ kill)
  /\ broadcastUnderKill' = (broadcastUnderKill \/ kill)
  /\ soldBelowCost' = (soldBelowCost \/ BelowCostViolation)
  /\ liveWriteUnarmed' = (liveWriteUnarmed \/ ~ArmSatisfied(kind))
  /\ sellClearance' = "NONE"   \* consumed by take_sell_sign_clearance
  /\ \/ \* Confirmed on chain -> consumes exact allowance
        /\ st' = "COMMITTED"
        /\ gasReserved' = FALSE
        /\ IF kind \in BaseSwapKinds
           THEN /\ allowanceAmt' = IF allowanceAmt >= reqAmt THEN allowanceAmt - reqAmt ELSE 0
                /\ allowanceSpender' = IF allowanceAmt' = 0 THEN "NONE" ELSE allowanceSpender
                /\ allowanceOwner' = IF allowanceAmt' = 0 THEN 0 ELSE allowanceOwner
                /\ UNCHANGED <<allowanceExact, allowanceResetDue>>
           ELSE UNCHANGED allowVars
        /\ wBuyCommitted' = (wBuyCommitted \/ kind = "BUY")
        /\ wSellCommitted' = (wSellCommitted \/ kind \in NormalSellKinds)
        /\ wPanicBelowCost' = (wPanicBelowCost \/ (kind = "SELL_PANIC" /\ ~NetClears(quoteMinOut)))
        /\ wRefillCommitted' = (wRefillCommitted \/ kind = "REFILL_BASE")
     \/ \* Reverted on chain -> allowance NOT consumed
        /\ IF POLICY = "strict" /\ allowanceAmt > 0 /\ MUTANT # "p3a_standing_after_abort"
           THEN /\ st' = "REVOKING"
                /\ UNCHANGED gasReserved
           ELSE /\ st' = "ABORTED"
                /\ gasReserved' = FALSE
        /\ UNCHANGED <<allowVars, wBuyCommitted, wSellCommitted, wPanicBelowCost, wRefillCommitted>>
     \/ \* 30s receipt timeout after approve -> enters S25 timeout-revoke path
        /\ didApproveThis
        /\ st' = "TIMEOUT_WAIT"
        /\ UNCHANGED <<gasReserved, allowVars, wBuyCommitted, wSellCommitted,
                       wPanicBelowCost, wRefillCommitted>>
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, nextIntent, curIntent, chain, kind,
                 reqAmt, didApproveThis, basisFloor, feeUsd, quoteMinOut, tightened,
                 wReusedStanding, wKillMidflight, wConfigWrite>>

\* S25 post-timeout revoke (base_executor.py:2262-2291 / refill-fix :2668-2697)
BaseTimeoutRevoke ==
  /\ st = "TIMEOUT_WAIT"
  /\ LET killChecked == (MUTANT # "p1_revoke_ignores_kill")
     IN killChecked => ~kill
  /\ signedUnderKill' = (signedUnderKill \/ kill)
  /\ broadcastUnderKill' = (broadcastUnderKill \/ kill)
  /\ allowanceAmt' = 0
  /\ allowanceSpender' = "NONE"
  /\ allowanceOwner' = 0
  /\ allowanceExact' = TRUE
  /\ allowanceResetDue' = FALSE
  /\ st' = "ABORTED"
  /\ gasReserved' = FALSE
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, nextIntent, curIntent, chain, kind,
                 reqAmt, armedLegs, didApproveThis, sellVars, soldBelowCost, liveWriteUnarmed,
                 wBuyCommitted, wSellCommitted, wPanicBelowCost, wRefillCommitted,
                 wReusedStanding, wKillMidflight, wConfigWrite>>

\* Strict-P3a revoke transition (requires ~kill; clears standing allowance before terminal ABORTED)
StrictRevoke ==
  /\ st = "REVOKING"
  /\ ~kill
  /\ allowanceAmt' = 0
  /\ allowanceSpender' = "NONE"
  /\ allowanceOwner' = 0
  /\ allowanceExact' = TRUE
  /\ allowanceResetDue' = FALSE
  /\ st' = "ABORTED"
  /\ gasReserved' = FALSE
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, nextIntent, curIntent, chain, kind,
                 reqAmt, armedLegs, didApproveThis, sellVars, ghostVars>>

-----------------------------------------------------------------------------
(* Solana 2-step Sign -> Broadcast *)

SolanaSign ==
  /\ chain = "solana"
  /\ ReadyToSign
  /\ "swap" \notin armedLegs
  /\ ~kill                                \* solana_executor.cdp_sign_solana_tx :318
  /\ armedLegs' = armedLegs \cup {"swap"}
  /\ signedUnderKill' = (signedUnderKill \/ kill)
  /\ soldBelowCost' = (soldBelowCost \/ BelowCostViolation)
  /\ liveWriteUnarmed' = (liveWriteUnarmed \/ ~ArmSatisfied(kind))
  /\ sellClearance' = "NONE"
  /\ st' = "SOL_SIGNED"
  /\ UNCHANGED <<envVars, allowVars, nextIntent, curIntent, chain, kind, reqAmt,
                 didApproveThis, basisFloor, feeUsd, quoteMinOut, tightened,
                 broadcastUnderKill, wBuyCommitted, wSellCommitted, wPanicBelowCost,
                 wRefillCommitted, wReusedStanding, wKillMidflight, wConfigWrite>>

SolanaBroadcast ==
  /\ chain = "solana"
  /\ st = "SOL_SIGNED"
  /\ LET killChecked == ~(MUTANT = "p1_sol_transfer_bcast_kill" /\ kind = "TRANSFER_SOL")
     IN killChecked => ~kill
  /\ broadcastUnderKill' = (broadcastUnderKill \/ kill)
  /\ gasReserved' = FALSE
  /\ \/ \* Confirmed
        /\ st' = "COMMITTED"
        /\ wBuyCommitted' = (wBuyCommitted \/ kind = "BUY")
        /\ wSellCommitted' = (wSellCommitted \/ kind \in NormalSellKinds)
        /\ wPanicBelowCost' = (wPanicBelowCost \/ (kind = "SELL_PANIC" /\ ~NetClears(quoteMinOut)))
        /\ wRefillCommitted' = (wRefillCommitted \/ kind = "REFILL_SOL")
     \/ \* Failed / dropped
        /\ st' = "ABORTED"
        /\ UNCHANGED <<wBuyCommitted, wSellCommitted, wPanicBelowCost, wRefillCommitted>>
  /\ UNCHANGED <<kill, execLive, armOpen, configGrant, allowVars, nextIntent, curIntent,
                 chain, kind, reqAmt, armedLegs, didApproveThis, sellVars,
                 signedUnderKill, soldBelowCost, liveWriteUnarmed,
                 wReusedStanding, wKillMidflight, wConfigWrite>>

-----------------------------------------------------------------------------
Next ==
  \/ ToggleKill
  \/ ToggleExecLive
  \/ ToggleArm
  \/ IssueConfigGrant
  \/ MarkResetDue
  \/ ResetToIdle
  \/ StartTradeOrRefill
  \/ ExecuteConfigWrite
  \/ QuoteSwap
  \/ BaseApprove0
  \/ BaseApproveExact
  \/ AbortOnKill
  \/ BuildSwap
  \/ G1Eval
  \/ BaseSignAndSend
  \/ BaseTimeoutRevoke
  \/ StrictRevoke
  \/ SolanaSign
  \/ SolanaBroadcast

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Type invariant *)

TypeOK ==
  /\ kill \in BOOLEAN
  /\ execLive \in BOOLEAN
  /\ armOpen \in BOOLEAN
  /\ configGrant \in {"NONE", "ISSUED", "SPENT"}
  /\ gasReserved \in BOOLEAN
  /\ allowanceAmt \in 0..(MaxAmt + 1)
  /\ allowanceSpender \in {"NONE", "PINNED_V5", "OTHER"}
  /\ allowanceOwner \in Intents \cup {0}
  /\ allowanceExact \in BOOLEAN
  /\ allowanceResetDue \in BOOLEAN
  /\ nextIntent \in 1..3
  /\ curIntent \in Intents \cup {0}
  /\ chain \in {"NONE", "base", "solana"}
  /\ kind \in Kinds
  /\ st \in {"IDLE", "OPEN", "QUOTED", "APPROVED", "BUILT", "G1_CLEARED",
             "SOL_SIGNED", "TIMEOUT_WAIT", "REVOKING", "COMMITTED", "ABORTED"}
  /\ reqAmt \in 0..MaxAmt
  /\ armedLegs \subseteq {"approve0", "approve", "swap"}
  /\ didApproveThis \in BOOLEAN
  /\ basisFloor \in Floors \cup {NONE_VAL, UNKNOWN_VAL, STALE_VAL}
  /\ feeUsd \in Fees \cup {NONE_VAL, UNKNOWN_VAL}
  /\ quoteMinOut \in 0..3
  /\ tightened \in BOOLEAN
  /\ sellClearance \in {"NONE", "STAGEB", "PANIC_EXEMPT", "PE_EXEMPT"}

-----------------------------------------------------------------------------
(* Safety Properties P1, P1b, P2, P3a, P3b, P4 *)

\* P1: No signature of any kind while KILL is on.
P1_NoSignUnderKill == ~signedUnderKill

\* P1b: No broadcast of any kind while KILL is on (covers Solana sign->broadcast gap).
P1b_NoBroadcastUnderKill == ~broadcastUnderKill

\* P2: No normal sell below cost (net-of-fees >= floor; unknown/stale basis or unknown fee fails closed).
\*     Documented exemptions: SELL_PANIC and SELL_PROTECTIVE (T1-T4 typed evidence).
P2_NoSellBelowCost == ~soldBelowCost

\* P3a (strict): No allowance outlives its intent (at every terminal/idle state, allowance == 0).
P3a_NoStandingAllowance ==
  (st \in {"IDLE", "COMMITTED", "ABORTED"}) => allowanceAmt = 0

\* P3b (as-built on reuse-policy): Every standing allowance is exact-amount,
\*     to the pinned v5 spender, tied to an intent, and bounded by MaxAmt (reused or zero-reset).
P3b_AllowancePolicy ==
  (allowanceAmt > 0) =>
    /\ allowanceSpender = "PINNED_V5"
    /\ allowanceOwner \in Intents
    /\ allowanceExact
    /\ allowanceAmt <= MaxAmt

\* P4: No LIVE write/sign without the required arm gate open.
P4_NoLiveWriteWithoutArm == ~liveWriteUnarmed

-----------------------------------------------------------------------------
(* Non-vacuity witnesses: TLC MUST violate each W_* (outcome is reachable) *)

W_buy_committed         == ~wBuyCommitted
W_sell_committed        == ~wSellCommitted
W_sell_panic_below_cost == ~wPanicBelowCost
W_refill_committed      == ~wRefillCommitted
W_reuse_standing        == ~wReusedStanding
W_kill_midflight        == ~wKillMidflight
W_config_write          == ~wConfigWrite

=============================================================================
