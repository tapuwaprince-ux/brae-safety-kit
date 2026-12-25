----------------------------- MODULE SleeveLimit -----------------------------
(***************************************************************************)
(* Model sleeve limit at the shared buy door,          *)
(* formal specification                                  *)
(*                                                                         *)
(* Environment. Orders come from any entry (Entries) with any proposed     *)
(* amount; upstream multipliers and caps apply in any order (Size picks    *)
(* any amount); several orders are in flight in one cycle and interleave;  *)
(* the sleeve view lags (Refresh is rare and may happen mid-flight) or is  *)
(* unknown; a limit (the dial) changes between buys; sells run alongside.  *)
(*                                                                         *)
(* Values are integer units of book value / BOOK_UNITS at fixed prices (a buy      *)
(* moves cash into a token, so total book value does not move). A sleeve's value is the *)
(* sum of its members' values; targets are per asset (the yaml targets).   *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (section 8.6 mutant table) or      *)
(* "none". ENFORCE is the sleeve.enforce cell (TRUE: the door refuses;     *)
(* FALSE: shadow, the refusal is logged as would_refuse and the buy goes). *)
(*                                                                         *)
(* Action -> implementing function:                                        *)
(*   Propose / Size     the entry's sizer (multipliers, caps, any order);  *)
(*                      HeadroomEntries cap by sleeve_engine.headroom_usd  *)
(*   WriteIntent        write_ahead_intent_journal.write_intent (BUY row,  *)
(*                      written by execute_buy BEFORE the door)            *)
(*   Gate               execute_buy liquidity cap / check_trade_allowed:   *)
(*                      may only lower the amount                          *)
(*   Door               sleeve_engine.check_buy, called last in            *)
(*                      live_executor.execute_live_trade (W9 door hunk);   *)
(*                      pending = sleeve_engine.pending_buys_usd           *)
(*   Exec               the chain executor                                 *)
(*   Refresh / Lose     sleeve_engine.run (cycle_extensions) over a new    *)
(*                      book view; a non-FRESH book view                   *)
(*   ChangeLimit        policy.param("sleeve.limit_frac") resolving a new  *)
(*                      value (dial / surface change)                      *)
(*                                                                         *)
(* the limit the door applies is derived at decision time   *)
(* (sleeve_engine._limit_for): Min(target x (1 + band), cap), with the     *)
(* sleeve's target the sum of its members' targets, band = BandNum /       *)
(* BandDen (drift.band_upper x drift.band_mult x sleeve.band_scale) and    *)
(* cap the sleeve.limit_frac cell (`limit`). Integer division floors, so   *)
(* the modelled limit is never above the exact one. Mutant band_on_book     *)
(* applies the band to total book value instead of to the sleeve's target (the P-2      *)
(* fault): the door then allows more than the derived limit.               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Orders, Entries, HeadroomEntries, SkipEntry, MaxAmt, LimitVals,
          ENFORCE, MUTANT, RefreshBudget, LoseBudget, LimitBudget,
          BandNum, BandDen, BookUnits

ASSUME HeadroomEntries \subseteq Entries /\ SkipEntry \in Entries
ASSUME MUTANT \in {"none", "check_before_sizing", "multiplier_after_check",
                   "entry_skips_door", "lagging_view_ignores_pending",
                   "unknown_view_passes", "shrink_at_door", "band_on_book"}
ASSUME BandNum \in Nat /\ BandDen \in Nat \ {0} /\ BookUnits \in Nat

Sleeves == {"S1", "S2"}
Assets == {"a1", "a2", "a3"}
SleeveOf == [a \in Assets |-> IF a = "a3" THEN "S2" ELSE "S1"]
Target == [a \in Assets |-> CASE a = "a1" -> 2 [] a = "a2" -> 1 [] a = "a3" -> 3]
InitHeld == [a \in Assets |-> CASE a = "a1" -> 1 [] a = "a2" -> 1 [] a = "a3" -> 2]
Members(s) == {a \in Assets : SleeveOf[a] = s}
Amounts == 1..MaxAmt
Min(x, y) == IF x < y THEN x ELSE y

RECURSIVE SumOver(_, _)
SumOver(f, S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumOver(f, S \ {x})

VARIABLES
  held,        \* executed holdings per asset (the chain)
  viewVal,     \* the sleeve view's value per sleeve (lags)
  viewDrift,   \* the view's drift per sleeve, as stored by Refresh
  viewADrift,  \* the view's drift per asset, as stored by Refresh
  viewKnown,   \* the book view is FRESH and the model OK
  limit,       \* current sleeve.limit_frac per sleeve (units)
  pc, dir, asset, entry, amt,
  intentAmt,   \* amount on the BUY intent row (0 = none written)
  doorIn, doorOut, doorUnknown,
  execAmt, sinceView, capped,
  budgets,
  breach, refusedOnPending, cappedPassed, execUnknown

vars == <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, pc, dir, asset, entry, amt,
          intentAmt, doorIn, doorOut, doorUnknown, execAmt, sinceView, capped, budgets,
          breach, refusedOnPending, cappedPassed, execUnknown>>

SleeveVal(h, s) == SumOver(h, Members(s))
ADrift(h) == [a \in Assets |-> h[a] - Target[a]]
SleeveTarget(s) == SumOver(Target, Members(s))

\* the derived limit (the truth NoBreach judges against) and the limit the door applies.
Derived(s) == (SleeveTarget(s) * (BandDen + BandNum)) \div BandDen
EffLimit(s) == Min(Derived(s), limit[s])
DoorLimit(s) == IF MUTANT = "band_on_book"
                THEN Min(SleeveTarget(s) + (BookUnits * BandNum) \div BandDen, limit[s])
                ELSE EffLimit(s)

(* A buy intent is counted while it is open, and after its execution until  *)
(* a Refresh folds it into the view. A refused intent is aborted.           *)
Counted(o) == /\ dir[o] = "buy" /\ intentAmt[o] > 0
              /\ \/ pc[o] \in {"intent", "gated", "passed", "resized"}
                 \/ (pc[o] = "done" /\ execAmt[o] > 0 /\ sinceView[o])
PendingOthers(o, s) ==
  LET P == {o2 \in Orders \ {o} : Counted(o2) /\ SleeveOf[asset[o2]] = s}
  IN SumOver(intentAmt, P)
Pending(o, s) == IF MUTANT = "lagging_view_ignores_pending" THEN 0 ELSE PendingOthers(o, s)
Headroom(o) == DoorLimit(SleeveOf[asset[o]]) - viewVal[SleeveOf[asset[o]]] - PendingOthers(o, SleeveOf[asset[o]])

Init ==
  /\ held = InitHeld
  /\ viewVal = [s \in Sleeves |-> SleeveVal(InitHeld, s)]
  /\ viewADrift = ADrift(InitHeld)
  /\ viewDrift = [s \in Sleeves |-> SleeveVal(InitHeld, s) - SleeveTarget(s)]
  /\ viewKnown = TRUE
  /\ limit \in [Sleeves -> LimitVals]
  /\ \A s \in Sleeves : SleeveVal(InitHeld, s) <= EffLimit(s)
  /\ pc = [o \in Orders |-> "idle"]
  /\ dir = [o \in Orders |-> "buy"]
  /\ asset = [o \in Orders |-> "a1"]
  /\ entry = [o \in Orders |-> SkipEntry]
  /\ amt = [o \in Orders |-> 0]
  /\ intentAmt = [o \in Orders |-> 0]
  /\ doorIn = [o \in Orders |-> 0]
  /\ doorOut = [o \in Orders |-> 0]
  /\ doorUnknown = [o \in Orders |-> FALSE]
  /\ execAmt = [o \in Orders |-> 0]
  /\ sinceView = [o \in Orders |-> FALSE]
  /\ capped = [o \in Orders |-> FALSE]
  /\ budgets = [r |-> RefreshBudget, l |-> LoseBudget, c |-> LimitBudget]
  /\ breach = FALSE /\ refusedOnPending = FALSE /\ cappedPassed = FALSE /\ execUnknown = FALSE

Propose(o) ==
  /\ pc[o] = "idle"
  /\ \E d \in {"buy", "sell"}, a \in Assets, e \in Entries, x \in Amounts :
       /\ (d = "sell" => held[a] > 0)
       /\ dir' = [dir EXCEPT ![o] = d] /\ asset' = [asset EXCEPT ![o] = a]
       /\ entry' = [entry EXCEPT ![o] = e] /\ amt' = [amt EXCEPT ![o] = x]
  /\ pc' = [pc EXCEPT ![o] = "proposed"]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, intentAmt, doorIn, doorOut,
                 doorUnknown, execAmt, sinceView, capped, budgets, breach, refusedOnPending,
                 cappedPassed, execUnknown>>

(* Upstream sizing: multipliers and caps in any order give any amount.      *)
(* A headroom entry then caps its own proposal (advisory, upstream).        *)
SizeTo(o, x) ==
  IF entry[o] \in HeadroomEntries /\ viewKnown /\ dir[o] = "buy"
  THEN Min(x, Headroom(o)) ELSE x

Size(o) ==
  /\ MUTANT # "check_before_sizing"
  /\ pc[o] = "proposed"
  /\ \E x \in Amounts :
       LET y == SizeTo(o, x) IN
       /\ amt' = [amt EXCEPT ![o] = y]
       /\ capped' = [capped EXCEPT ![o] = (y < x)]
       /\ pc' = [pc EXCEPT ![o] = IF y <= 0 THEN "done" ELSE "sized"]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, dir, asset, entry, intentAmt,
                 doorIn, doorOut, doorUnknown, execAmt, sinceView, budgets, breach,
                 refusedOnPending, cappedPassed, execUnknown>>

(* execute_buy writes the BUY intent before the door; a sell writes no buy  *)
(* intent. Under check_before_sizing the order skips Size here.             *)
WriteIntent(o) ==
  /\ pc[o] = IF MUTANT = "check_before_sizing" THEN "proposed" ELSE "sized"
  /\ intentAmt' = [intentAmt EXCEPT ![o] = IF dir[o] = "buy" THEN amt[o] ELSE 0]
  /\ pc' = [pc EXCEPT ![o] = "intent"]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, dir, asset, entry, amt,
                 doorIn, doorOut, doorUnknown, execAmt, sinceView, capped, budgets, breach,
                 refusedOnPending, cappedPassed, execUnknown>>

(* Gates between the intent and the door may only lower the amount.         *)
Gate(o) ==
  /\ pc[o] = "intent"
  /\ \E x \in 1..amt[o] : amt' = [amt EXCEPT ![o] = x]
  /\ pc' = [pc EXCEPT ![o] = "gated"]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, dir, asset, entry, intentAmt,
                 doorIn, doorOut, doorUnknown, execAmt, sinceView, capped, budgets, breach,
                 refusedOnPending, cappedPassed, execUnknown>>

(* The door: sleeve_engine.check_buy. Returns ok or refuses; never resizes. *)
Door(o) ==
  /\ pc[o] = "gated"
  /\ LET s == SleeveOf[asset[o]]
         over == viewVal[s] + Pending(o, s) + amt[o] > DoorLimit(s)
         overNoPending == viewVal[s] + amt[o] > DoorLimit(s)
         skip == MUTANT = "entry_skips_door" /\ entry[o] = SkipEntry
         unknownPass == MUTANT = "unknown_view_passes"
         refuseUnknown == ~viewKnown /\ ~unknownPass
         shrink == MUTANT = "shrink_at_door" /\ viewKnown /\ over /\ Headroom(o) >= 1
         refuse == /\ dir[o] = "buy" /\ ENFORCE /\ ~skip
                   /\ (refuseUnknown \/ (viewKnown /\ over)) /\ ~shrink
     IN /\ doorIn' = [doorIn EXCEPT ![o] = amt[o]]
        /\ doorUnknown' = [doorUnknown EXCEPT ![o] = ~viewKnown]
        /\ IF refuse
           THEN /\ pc' = [pc EXCEPT ![o] = "refused"]
                /\ doorOut' = [doorOut EXCEPT ![o] = 0]
                /\ amt' = amt
                /\ refusedOnPending' = (refusedOnPending \/ (viewKnown /\ ~overNoPending))
           ELSE /\ pc' = [pc EXCEPT ![o] = "passed"]
                /\ IF shrink /\ dir[o] = "buy" /\ ENFORCE
                   THEN /\ amt' = [amt EXCEPT ![o] = Headroom(o)]
                        /\ doorOut' = [doorOut EXCEPT ![o] = Headroom(o)]
                   ELSE /\ amt' = amt
                        /\ doorOut' = [doorOut EXCEPT ![o] = amt[o]]
                /\ UNCHANGED refusedOnPending
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, dir, asset, entry, intentAmt,
                 execAmt, sinceView, capped, budgets, breach, cappedPassed, execUnknown>>

(* check_before_sizing: sizing runs after the door.                         *)
LateSize(o) ==
  /\ MUTANT = "check_before_sizing"
  /\ pc[o] = "passed"
  /\ \E x \in Amounts : amt' = [amt EXCEPT ![o] = x]
  /\ pc' = [pc EXCEPT ![o] = "resized"]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, limit, dir, asset, entry, intentAmt,
                 doorIn, doorOut, doorUnknown, execAmt, sinceView, capped, budgets, breach,
                 refusedOnPending, cappedPassed, execUnknown>>

Exec(o) ==
  /\ pc[o] = IF MUTANT = "check_before_sizing" THEN "resized" ELSE "passed"
  /\ \E x \in (IF MUTANT = "multiplier_after_check" THEN amt[o]..MaxAmt ELSE {amt[o]}) :
       LET s == SleeveOf[asset[o]]
           newHeld == IF dir[o] = "buy"
                      THEN [held EXCEPT ![asset[o]] = @ + x]
                      ELSE [held EXCEPT ![asset[o]] = @ - Min(x, @)]
       IN /\ held' = newHeld
          /\ execAmt' = [execAmt EXCEPT ![o] = x]
          /\ breach' = (breach \/ (dir[o] = "buy" /\ ENFORCE /\ SleeveVal(newHeld, s) > EffLimit(s)))
          /\ execUnknown' = (execUnknown \/ (dir[o] = "buy" /\ doorUnknown[o]))
          /\ cappedPassed' = (cappedPassed \/ (dir[o] = "buy" /\ capped[o]))
  /\ sinceView' = [sinceView EXCEPT ![o] = TRUE]
  /\ pc' = [pc EXCEPT ![o] = "done"]
  /\ UNCHANGED <<viewVal, viewDrift, viewADrift, viewKnown, limit, dir, asset, entry, amt, intentAmt,
                 doorIn, doorOut, doorUnknown, capped, budgets, refusedOnPending>>

(* sleeve_engine.run over a FRESH book view: values and drift from the      *)
(* chain; executed buys are folded in and stop counting as pending.         *)
Refresh ==
  /\ budgets.r > 0
  /\ viewVal' = [s \in Sleeves |-> SleeveVal(held, s)]
  /\ viewADrift' = ADrift(held)
  /\ viewDrift' = [s \in Sleeves |-> SleeveVal(held, s) - SleeveTarget(s)]
  /\ viewKnown' = TRUE
  /\ sinceView' = [o \in Orders |-> FALSE]
  /\ budgets' = [budgets EXCEPT !.r = @ - 1]
  /\ UNCHANGED <<held, limit, pc, dir, asset, entry, amt, intentAmt, doorIn, doorOut, doorUnknown,
                 execAmt, capped, breach, refusedOnPending, cappedPassed, execUnknown>>

Lose ==
  /\ budgets.l > 0 /\ viewKnown
  /\ viewKnown' = FALSE
  /\ budgets' = [budgets EXCEPT !.l = @ - 1]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, limit, pc, dir, asset, entry, amt, intentAmt,
                 doorIn, doorOut, doorUnknown, execAmt, sinceView, capped, breach,
                 refusedOnPending, cappedPassed, execUnknown>>

(* The dial or a limit changes between two buys (not between a pass at the *)
(* door and its execution).                                                 *)
ChangeLimit ==
  /\ budgets.c > 0
  /\ \A o \in Orders : pc[o] \notin {"passed", "resized"}
  /\ \E s \in Sleeves, v \in LimitVals : v # limit[s] /\ limit' = [limit EXCEPT ![s] = v]
  /\ budgets' = [budgets EXCEPT !.c = @ - 1]
  /\ UNCHANGED <<held, viewVal, viewDrift, viewADrift, viewKnown, pc, dir, asset, entry, amt, intentAmt,
                 doorIn, doorOut, doorUnknown, execAmt, sinceView, capped, breach,
                 refusedOnPending, cappedPassed, execUnknown>>

Next ==
  \/ \E o \in Orders : Propose(o) \/ Size(o) \/ WriteIntent(o) \/ Gate(o) \/ Door(o)
                       \/ LateSize(o) \/ Exec(o)
  \/ Refresh \/ Lose \/ ChangeLimit

Spec == Init /\ [][Next]_vars

Sym == Permutations(Orders)

(***************************************************************************)
(* Invariants (section 8.6)                                                *)
(***************************************************************************)
TypeOK ==
  /\ pc \in [Orders -> {"idle", "proposed", "sized", "intent", "gated", "passed", "resized", "done", "refused"}]
  /\ viewKnown \in BOOLEAN

\* No executed buy leaves its sleeve above its limit (enforced sleeves).
NoBreach == ~breach

\* Nothing raises an amount after the check.
LimitLast == \A o \in Orders : (pc[o] = "done" /\ dir[o] = "buy" /\ execAmt[o] > 0) => execAmt[o] <= doorOut[o]

\* A sell is never refused by the sleeve engine.
SellFree == \A o \in Orders : dir[o] = "sell" => pc[o] # "refused"

\* With an unknown view and enforcement on, no buy executes.
UnknownRefusesBuy == ENFORCE => ~execUnknown

\* A sleeve's drift equals the sum of its members' drifts.
DriftIsSum == \A s \in Sleeves : viewDrift[s] = SumOver(viewADrift, Members(s))

\* The door never changes an amount.
RefuseNotResize == \A o \in Orders : pc[o] \in {"passed", "resized", "done"} /\ doorIn[o] > 0 => doorOut[o] = doorIn[o]

(***************************************************************************)
(* Witnesses: TLC must report each violated (the condition is reachable).  *)
(***************************************************************************)
\* Two buys in one cycle: the second refuses on the first's pending value.
W_second_refused_on_pending == ~refusedOnPending
\* A buy capped upstream by headroom_usd that then passes the door.
W_headroom_capped_passes == ~cappedPassed
=============================================================================
