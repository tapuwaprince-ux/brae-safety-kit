---------------------------- MODULE GasBudget ----------------------------
(***************************************************************************)
(* Model, P7-C: the gas budget (formal specification and 5.5).      *)
(*                                                                         *)
(* One budget period (calendar month UTC; rollover is a Python test).      *)
(* Each refill r: Plan picks a target; Reserve appends RESERVE under the   *)
(* ledger lock iff reserved + spent + target <= Cap, else refuses (G-2,    *)
(* G-3); Sign is the signer call, allowed only while the reservation is    *)
(* open (gas_budget.claim_signer, once per reservation); the chain then    *)
(* either fills, paying some USDC 1..target (the exact approval bounds it  *)
(* by the target, G-4; it may be less), or the attempt aborts (nothing     *)
(* paid). A reserved refill may also abort before signing (crash; model *)
(* NEVER_ARMED). Settle books SPEND = the USDC paid (from the fill fact)   *)
(* or RELEASE on ABORTED, once (idempotent: replays are no-ops).           *)
(* buysArmed stays FALSE (model never arms buys); no refill action      *)
(* reads it (G-7).                                                         *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Refills, Cap, MaxAmt, MUTANT

ASSUME MUTANT \in {"none", "skip_reserve", "settle_target", "abort_keeps_reservation"}
ASSUME Cap \in Nat /\ MaxAmt \in Nat \ {0}

Amounts == 1..MaxAmt

VARIABLES
  st,         \* refill phase
  target,     \* USDC the planner asked for (0 until planned)
  ledger,     \* "none" | "open" | "spent" | "released"   (ledger status of r)
  resAmt,     \* atoms of r's RESERVE row (0 if none)
  spentAmt,   \* atoms of r's SPEND row (0 if none)
  paid,       \* USDC the chain actually took from the wallet for r
  outcome,    \* "none" | "filled" | "aborted"   (the fill fact / terminal row)
  signed,     \* r reached the signer
  everRes,    \* a RESERVE row for r exists
  settleSeen, \* Settle has processed r's outcome
  buysArmed

vars == <<st, target, ledger, resAmt, spentAmt, paid, outcome, signed, everRes, settleSeen, buysArmed>>

RECURSIVE SumOver(_, _)
SumOver(f, S) == IF S = {} THEN 0
                 ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + SumOver(f, S \ {x})

Held(r) == IF ledger[r] = "open" THEN resAmt[r]
           ELSE IF ledger[r] = "spent" THEN spentAmt[r] ELSE 0

Usage == SumOver([r \in Refills |-> Held(r)], Refills)
ChainPaid == SumOver(paid, Refills)

TypeOK ==
  /\ st \in [Refills -> {"idle", "planned", "refused", "reserved", "signed", "done"}]
  /\ target \in [Refills -> 0..MaxAmt]
  /\ ledger \in [Refills -> {"none", "open", "spent", "released"}]
  /\ resAmt \in [Refills -> 0..MaxAmt]
  /\ spentAmt \in [Refills -> 0..MaxAmt]
  /\ paid \in [Refills -> 0..MaxAmt]
  /\ outcome \in [Refills -> {"none", "filled", "aborted"}]
  /\ signed \in [Refills -> BOOLEAN]
  /\ everRes \in [Refills -> BOOLEAN]
  /\ settleSeen \in [Refills -> BOOLEAN]
  /\ buysArmed \in BOOLEAN

Init ==
  /\ st = [r \in Refills |-> "idle"]
  /\ target = [r \in Refills |-> 0]
  /\ ledger = [r \in Refills |-> "none"]
  /\ resAmt = [r \in Refills |-> 0]
  /\ spentAmt = [r \in Refills |-> 0]
  /\ paid = [r \in Refills |-> 0]
  /\ outcome = [r \in Refills |-> "none"]
  /\ signed = [r \in Refills |-> FALSE]
  /\ everRes = [r \in Refills |-> FALSE]
  /\ settleSeen = [r \in Refills |-> FALSE]
  /\ buysArmed = FALSE

Plan(r) ==
  /\ st[r] = "idle"
  /\ \E t \in Amounts : target' = [target EXCEPT ![r] = t]
  /\ st' = [st EXCEPT ![r] = "planned"]
  /\ UNCHANGED <<ledger, resAmt, spentAmt, paid, outcome, signed, everRes, settleSeen, buysArmed>>

\* gas_budget.reserve: atomic under the ledger lock.
Reserve(r) ==
  /\ st[r] = "planned"
  /\ IF Usage + target[r] <= Cap
       THEN /\ ledger' = [ledger EXCEPT ![r] = "open"]
            /\ resAmt' = [resAmt EXCEPT ![r] = target[r]]
            /\ everRes' = [everRes EXCEPT ![r] = TRUE]
            /\ st' = [st EXCEPT ![r] = "reserved"]
       ELSE /\ st' = [st EXCEPT ![r] = "refused"]      \* G-2 / G-3: refuse, never raise
            /\ UNCHANGED <<ledger, resAmt, everRes>>
  /\ UNCHANGED <<target, spentAmt, paid, outcome, signed, settleSeen, buysArmed>>

\* The signer call (adapter, after gas_budget.claim_signer).
Sign(r) ==
  /\ \/ st[r] = "reserved" /\ ledger[r] = "open"
     \/ MUTANT = "skip_reserve" /\ st[r] = "planned"   \* a path that never called reserve
  /\ st' = [st EXCEPT ![r] = "signed"]
  /\ signed' = [signed EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<target, ledger, resAmt, spentAmt, paid, outcome, everRes, settleSeen, buysArmed>>

\* Chain: the attempt fills (paying 1..target, possibly less than the target) or aborts.
Fill(r) ==
  /\ st[r] = "signed"
  /\ \E f \in 1..target[r] : paid' = [paid EXCEPT ![r] = f]
  /\ outcome' = [outcome EXCEPT ![r] = "filled"]
  /\ st' = [st EXCEPT ![r] = "done"]
  /\ UNCHANGED <<target, ledger, resAmt, spentAmt, signed, everRes, settleSeen, buysArmed>>

Abort(r) ==
  /\ st[r] \in {"signed", "reserved"}   \* failed on chain, or never signed (crash)
  /\ outcome' = [outcome EXCEPT ![r] = "aborted"]
  /\ st' = [st EXCEPT ![r] = "done"]
  /\ UNCHANGED <<target, ledger, resAmt, spentAmt, paid, signed, everRes, settleSeen, buysArmed>>

Resolve(r) == Fill(r) \/ Abort(r)

\* gas_budget.settle: SPEND from the fill fact, RELEASE on ABORTED.
Settle(r) ==
  /\ outcome[r] # "none"
  /\ ~settleSeen[r]
  /\ settleSeen' = [settleSeen EXCEPT ![r] = TRUE]
  /\ IF outcome[r] = "filled"
       THEN /\ ledger' = [ledger EXCEPT ![r] = "spent"]
            /\ spentAmt' = [spentAmt EXCEPT ![r] =
                              IF MUTANT = "settle_target" THEN target[r] ELSE paid[r]]
       ELSE /\ ledger' = IF ledger[r] = "open" /\ MUTANT # "abort_keeps_reservation"
                           THEN [ledger EXCEPT ![r] = "released"] ELSE ledger
            /\ UNCHANGED spentAmt
  /\ UNCHANGED <<st, target, resAmt, paid, outcome, signed, everRes, buysArmed>>

\* A replayed fact after settling changes nothing (idempotent per key).
Replay(r) ==
  /\ settleSeen[r]
  /\ UNCHANGED vars

Next == \E r \in Refills : Plan(r) \/ Reserve(r) \/ Sign(r) \/ Resolve(r) \/ Settle(r) \/ Replay(r)

Spec == Init /\ [][Next]_vars

Sym == Permutations(Refills)   \* safety configs only (symmetry is unsound for liveness)

\* The environment eventually resolves every signed or reserved attempt, and settle runs.
Fairness == \A r \in Refills : WF_vars(Sign(r)) /\ WF_vars(Resolve(r)) /\ WF_vars(Settle(r))
LiveSpec == Spec /\ Fairness

---------------------------------------------------------------------------
\* Invariants

CapHolds == Usage <= Cap                                  \* reserved + spent never exceeds the cap
ChainWithinCap == ChainPaid <= Cap                        \* the money actually converted
NoUnreservedSign == \A r \in Refills : signed[r] => everRes[r]
SpendIsFill == \A r \in Refills : ledger[r] = "spent" => spentAmt[r] = paid[r]   \* conservation
ReleaseOnlyUnpaid == \A r \in Refills : ledger[r] = "released" => paid[r] = 0
BuysStayOff == buysArmed = FALSE

\* Liveness: every reservation ends in SPEND or RELEASE.
ReservationCloses == \A r \in Refills : (ledger[r] = "open") ~> (ledger[r] \in {"spent", "released"})

\* Witness (its violation = reachable): a refill reaches the signer while buys are off.
W_refill_buys_off == ~(\E r \in Refills : signed[r] /\ ~buysArmed)
===========================================================================
