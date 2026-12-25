---------------------------- MODULE RailSettlement ----------------------------
(***************************************************************************)
(* Model RAILS + FEES, plan section 10.7 (formal specification build-out).    *)
(*                                                                         *)
(* One book, one valuation, two rails ("base", "solana"), one unit price.        *)
(* Units, pending subscriptions, payable redemptions and accrued fees are  *)
(* lines beside the valuation; outside money never enters the attested gross     *)
(* until it settles.                                                       *)
(*                                                                         *)
(* Environment: holders subscribe and redeem on either rail at any time;   *)
(* the mark price moves; the attestation goes non-FRESH; yield is paid; a  *)
(* settle lands, is dropped, or its outcome is unknown; a crash can happen *)
(* while a settle is in flight; free cash on a chain is short; a rate is   *)
(* changed through the write door (bounded by CeilM / CeilY).              *)
(*                                                                         *)
(* Abstractions (README): holders are aggregated per rail (the Python      *)
(* brute-force book checks per-holder arithmetic); the report and the      *)
(* settle of a rail are one step; the time between an epoch's cut and its  *)
(* close is instantaneous with respect to marks (Move is idle-only), so a  *)
(* value change inside an epoch can only come from settlement rounding;    *)
(* management accrual is one span per FRESH attestation; every variable is *)
(* journal-derived (durable) unless a mutant forgets it on Crash.          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    CashB, CashS,        \* free cash on each chain at seed (atoms, abstract)
    QtyB, QtyS,          \* non-cash position quantity on each chain
    MarkPx,              \* set of mark prices the market moves between
    UnitsB, UnitsS,      \* seed units on each rail (book is SEEDed: open)
    SubAmts,             \* subscription request sizes (cash atoms)
    YieldAmts,           \* yield payment sizes (cash atoms)
    MaxT,                \* bound on FRESH attestations (the clock)
    MaxEpoch,            \* bound on settlement epochs
    MaxMoves, MaxReqs, MaxYields, MaxRateChanges,   \* environment budget (bounds the model)
    RedAmts,             \* redemption request sizes (units)
    RateDen,             \* rates are r / RateDen
    CeilM, CeilY,        \* write-door ceilings; 0 = empty ceiling, only 0 validates
    MUTANT               \* "none" or one of the eight mutant names

Rails == {"base", "solana"}
InitCash == [r \in Rails |-> IF r = "base" THEN CashB ELSE CashS]
InitQty == [r \in Rails |-> IF r = "base" THEN QtyB ELSE QtyS]
InitUnits == [r \in Rails |-> IF r = "base" THEN UnitsB ELSE UnitsS]
NoReq == [amt |-> 0, t |-> 0]
NoRed == [u |-> 0, t |-> 0]
Zero == [r \in Rails |-> 0]

Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

RECURSIVE SumF(_, _)
SumF(f, S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumF(f, S \ {x})

VARIABLES
    cash, qty, px, units, payable,          \* the book on chain
    sub, red,                               \* pending requests per rail
    clock, att,                             \* latest attestation [book, t, fresh]
    rateM, rateY, accM, accY, paid, yieldTot, hasBase, fbase, accFresh,   \* fees
    phase, epoch, cut,                      \* settlement epoch
    st, lnd, landed, booked, viaUnknown,    \* settle intents (model shape)
    sPx, sT, eMint, eTake, eBurn, ePay,     \* what each rail settled this epoch
    ops                                     \* environment budget used [mv, rq, yd, rc]

vars == <<cash, qty, px, units, payable, sub, red, clock, att,
          rateM, rateY, accM, accY, paid, yieldTot, hasBase, fbase, accFresh,
          phase, epoch, cut, st, lnd, landed, booked, viaUnknown,
          sPx, sT, eMint, eTake, eBurn, ePay, ops>>
book == <<cash, qty, px, units, payable>>
reqs == <<sub, red>>
fees == <<rateM, rateY, accM, accY, paid, yieldTot, hasBase, fbase, accFresh>>
ep == <<phase, epoch, cut>>
intents == <<st, lnd, landed, booked, viaUnknown>>
eps == <<sPx, sT, eMint, eTake, eBurn, ePay>>

Pending == SumF([r \in Rails |-> sub[r].amt], Rails)
Gross == SumF(cash, Rails) + SumF([r \in Rails |-> qty[r] * px], Rails)
Owed == accM + accY - paid
PayableSum == SumF(payable, Rails)
BookNet == Gross - Owed - PayableSum
U == SumF(units, Rails)
Free(r) == cash[r] - payable[r]
\* What the attestation reports as the book's gross. The registry classes the rail's pending
\* account as outside the book; the mutant counts it in.
AttGross == IF MUTANT = "pending_counted_in_book" THEN Gross + Pending ELSE Gross
RailPx(r) == IF MUTANT = "price_per_rail" /\ units[r] > 0
             THEN Max(1, (cash[r] + qty[r] * px - payable[r]) \div units[r])
             ELSE cut.px

Init ==
    /\ cash = InitCash /\ qty = InitQty /\ px \in MarkPx /\ units = InitUnits /\ payable = Zero
    /\ sub = [r \in Rails |-> NoReq] /\ red = [r \in Rails |-> NoRed]
    /\ clock = 0 /\ att = [book |-> 0, t |-> 0, fresh |-> FALSE]
    /\ rateM = 0 /\ rateY = 0 /\ accM = 0 /\ accY = 0 /\ paid = 0 /\ yieldTot = 0
    /\ hasBase = FALSE /\ fbase = 0 /\ accFresh = TRUE
    /\ phase = "idle" /\ epoch = 0
    /\ cut = [px |-> 0, t |-> 0, fresh |-> FALSE, book |-> 0, u |-> 0, trueBook |-> 0]
    /\ st = [r \in Rails |-> "none"] /\ lnd = [r \in Rails |-> FALSE]
    /\ landed = Zero /\ booked = Zero /\ viaUnknown = [r \in Rails |-> FALSE]
    /\ sPx = Zero /\ sT = [r \in Rails |-> -1]
    /\ eMint = Zero /\ eTake = Zero /\ eBurn = Zero /\ ePay = Zero
    /\ ops = [mv |-> 0, rq |-> 0, yd |-> 0, rc |-> 0]

(* ---------------------------------------------------------------- market *)
\* Marks move only between epochs. A move makes the attestation stale. The mutant books a
\* yield share on the mark gain (an unrealised gain).
Move ==
    /\ phase = "idle" /\ ops.mv < MaxMoves
    /\ ops' = [ops EXCEPT !.mv = @ + 1]
    /\ \E p \in MarkPx \ {px} :
        /\ px' = p
        /\ accY' = IF MUTANT = "fee_on_book_mark" /\ p > px
                   THEN accY + (rateY * SumF(qty, Rails) * (p - px)) \div RateDen
                   ELSE accY
    /\ att' = [att EXCEPT !.fresh = FALSE]
    /\ UNCHANGED <<cash, qty, units, payable, reqs, clock, rateM, rateY, accM, paid, yieldTot,
                   hasBase, fbase, accFresh, ep, intents, eps>>

(* ----------------------------------------------------------- attestation *)
\* A FRESH attestation: management accrues for the span since the last FRESH one, on that
\* last FRESH value (fbase), then the new FRESH book_net becomes the base.
AttestFresh ==
    /\ phase = "idle" /\ clock < MaxT
    /\ LET newM == IF hasBase THEN accM + (rateM * fbase) \div RateDen ELSE accM
           g == AttGross
       IN /\ accM' = newM
          /\ fbase' = g - (newM + accY - paid) - PayableSum
          /\ att' = [book |-> g, t |-> clock + 1, fresh |-> TRUE]
    /\ clock' = clock + 1 /\ hasBase' = TRUE
    /\ UNCHANGED <<book, reqs, rateM, rateY, accY, paid, yieldTot, accFresh, ep, intents, eps>>
    /\ UNCHANGED ops

\* A non-FRESH sample. Correct code accrues nothing on it; the mutant accrues on it.
AttestStale ==
    /\ att.fresh
    /\ att' = [att EXCEPT !.fresh = FALSE]
    /\ IF MUTANT = "accrue_on_unknown" /\ hasBase
       THEN /\ accM' = accM + (rateM * att.book) \div RateDen
            /\ accFresh' = FALSE
       ELSE UNCHANGED <<accM, accFresh>>
    /\ UNCHANGED <<book, reqs, clock, rateM, rateY, accY, paid, yieldTot, hasBase, fbase, ep, intents, eps>>
    /\ UNCHANGED ops

(* -------------------------------------------------------------- requests *)
Subscribe(r, a) ==
    /\ phase = "idle" /\ sub[r].amt = 0 /\ ops.rq < MaxReqs
    /\ ops' = [ops EXCEPT !.rq = @ + 1]
    /\ sub' = [sub EXCEPT ![r] = [amt |-> a, t |-> clock]]
    /\ UNCHANGED <<book, red, clock, att, fees, ep, intents, eps>>

Redeem(r, n) ==
    /\ phase = "idle" /\ red[r].u = 0 /\ n <= units[r] /\ ops.rq < MaxReqs
    /\ ops' = [ops EXCEPT !.rq = @ + 1]
    /\ red' = [red EXCEPT ![r] = [u |-> n, t |-> clock]]
    /\ UNCHANGED <<book, sub, clock, att, fees, ep, intents, eps>>

(* ------------------------------------------------------------ settlement *)
\* 1 Cut + 2 Price: a FRESH attestation; unit price = floor(book_net / units).
Cut ==
    /\ phase = "idle" /\ epoch < MaxEpoch
    /\ (att.fresh \/ MUTANT = "settle_at_stale_book")
    /\ U > 0
    /\ LET bv == att.book - Owed - PayableSum
           p == bv \div U
       IN /\ bv >= 0 /\ p >= 1
          /\ cut' = [px |-> p, t |-> att.t, fresh |-> att.fresh, book |-> bv, u |-> U, trueBook |-> BookNet]
    /\ phase' = "open" /\ epoch' = epoch + 1
    /\ st' = [r \in Rails |-> "todo"] /\ lnd' = [r \in Rails |-> FALSE]
    /\ landed' = Zero /\ booked' = Zero /\ viaUnknown' = [r \in Rails |-> FALSE]
    /\ sPx' = Zero /\ sT' = [r \in Rails |-> -1]
    /\ eMint' = Zero /\ eTake' = Zero /\ eBurn' = Zero /\ ePay' = Zero
    /\ UNCHANGED <<book, reqs, clock, att, fees>>
    /\ UNCHANGED ops

\* 3 Report + 4 Settle, as one intent per rail. Subscriptions mint floor(cash / price) units and
\* the remainder goes back to the subscriber; redemptions burn units for units x price, only up
\* to the free cash on the rail's chain; what cannot be paid stays pending. The outcome is
\* CONFIRMED, DROPPED (definitive), or UNKNOWN (landed or not).
SettleSend(r) ==
    /\ phase = "open"
    /\ st[r] \in {"todo", "dropped"}
    /\ LET p == RailPx(r)
           late == MUTANT = "settle_at_stale_book"
           subOK == sub[r].amt > 0 /\ (sub[r].t < cut.t \/ late)
           a == IF subOK THEN sub[r].amt ELSE 0
           n == IF MUTANT = "round_up_units" THEN (a + p - 1) \div p ELSE a \div p
           take == IF MUTANT = "round_up_units" THEN a ELSE n * p
           redOK == red[r].u > 0 /\ (red[r].t < cut.t \/ late)
           ru == IF redOK THEN red[r].u ELSE 0
           short == ru * p > Free(r)
           sale == MUTANT = "redeem_forces_sale" /\ short
           m == IF MUTANT = "redeem_forces_sale" THEN ru ELSE Min(ru, Free(r) \div p)
           payout == m * p
           tSub == IF subOK THEN sub[r].t ELSE -1
           tRed == IF redOK /\ m > 0 THEN red[r].t ELSE -1
       IN \E outcome \in {"confirmed", "dropped", "unknown"} :
          \E land \in (IF outcome = "confirmed" THEN {TRUE}
                       ELSE IF outcome = "dropped" THEN {FALSE} ELSE BOOLEAN) :
            /\ st' = [st EXCEPT ![r] = outcome]
            /\ lnd' = [lnd EXCEPT ![r] = land]
            /\ IF land
               THEN /\ units' = [units EXCEPT ![r] = @ + n - m]
                    /\ cash' = [cash EXCEPT ![r] = @ + take + (IF sale THEN qty[r] * px ELSE 0)]
                    /\ qty' = IF sale THEN [qty EXCEPT ![r] = 0] ELSE qty
                    /\ payable' = [payable EXCEPT ![r] = @ + payout]
                    /\ sub' = IF subOK THEN [sub EXCEPT ![r] = NoReq] ELSE sub
                    /\ red' = IF redOK
                              THEN [red EXCEPT ![r] = IF ru - m = 0 THEN NoRed ELSE [u |-> ru - m, t |-> red[r].t]]
                              ELSE red
                    /\ landed' = [landed EXCEPT ![r] = @ + 1]
                    /\ sPx' = [sPx EXCEPT ![r] = p]
                    /\ sT' = [sT EXCEPT ![r] = Max(@, Max(tSub, tRed))]
                    /\ eMint' = [eMint EXCEPT ![r] = @ + n]
                    /\ eTake' = [eTake EXCEPT ![r] = @ + take]
                    /\ eBurn' = [eBurn EXCEPT ![r] = @ + m]
                    /\ ePay' = [ePay EXCEPT ![r] = @ + payout]
                    /\ att' = [att EXCEPT !.fresh = FALSE]
               ELSE UNCHANGED <<book, reqs, landed, sPx, sT, eMint, eTake, eBurn, ePay, att>>
    /\ UNCHANGED <<px, clock, fees, ep, booked, viaUnknown>>
    /\ UNCHANGED ops

\* Model read-back resolves an UNKNOWN outcome.
Resolve(r) ==
    /\ st[r] = "unknown"
    /\ st' = [st EXCEPT ![r] = IF lnd[r] THEN "confirmed" ELSE "dropped"]
    /\ viaUnknown' = [viaUnknown EXCEPT ![r] = lnd[r]]
    /\ UNCHANGED <<book, reqs, clock, att, fees, ep, lnd, landed, booked, eps>>
    /\ UNCHANGED ops

\* 5 Record: one ledger row per rail per epoch, only after CONFIRMED.
Book(r) ==
    /\ st[r] = "confirmed"
    /\ st' = [st EXCEPT ![r] = "booked"]
    /\ booked' = [booked EXCEPT ![r] = @ + 1]
    /\ UNCHANGED <<book, reqs, clock, att, fees, ep, lnd, landed, viaUnknown, eps>>
    /\ UNCHANGED ops

\* A crash while a settle is in flight. The intent journal is durable, so correct code resumes
\* from it (no change). The mutant forgets the in-flight settle and sends it again.
Crash ==
    /\ phase = "open"
    /\ \E r \in Rails : st[r] = "unknown"
    /\ MUTANT = "double_settle"
    /\ st' = [r \in Rails |-> IF st[r] = "unknown" THEN "todo" ELSE st[r]]
    /\ UNCHANGED <<book, reqs, clock, att, fees, ep, lnd, landed, booked, viaUnknown, eps>>
    /\ UNCHANGED ops

\* The epoch closes once nothing is in flight; unsettled requests stay pending.
Close ==
    /\ phase = "open"
    /\ \A r \in Rails : st[r] \in {"todo", "dropped", "booked"}
    /\ phase' = "idle"
    /\ UNCHANGED <<book, reqs, clock, att, fees, epoch, cut, intents, eps>>
    /\ UNCHANGED ops

(* ------------------------------------------------------- cash movements *)
\* Cash paid out of banked profit to unit holders. The yield share accrues on it.
YieldPaid(r, y) ==
    /\ phase = "idle" /\ y <= Free(r) /\ ops.yd < MaxYields
    /\ ops' = [ops EXCEPT !.yd = @ + 1]
    /\ cash' = [cash EXCEPT ![r] = @ - y]
    /\ yieldTot' = yieldTot + y
    /\ accY' = accY + (rateY * y) \div RateDen
    /\ att' = [att EXCEPT !.fresh = FALSE]
    /\ UNCHANGED <<qty, px, units, payable, reqs, clock, rateM, rateY, accM, paid, hasBase, fbase,
                   accFresh, ep, intents, eps>>

\* A FEE_CRYSTALLISED intent pays accrued fees to the fee wallet, within free cash.
Crystallise(r) ==
    /\ phase = "idle"
    /\ LET f == Min(Owed, Free(r))
       IN /\ f > 0
          /\ cash' = [cash EXCEPT ![r] = @ - f]
          /\ paid' = paid + f
    /\ att' = [att EXCEPT !.fresh = FALSE]
    /\ UNCHANGED <<qty, px, units, payable, reqs, clock, rateM, rateY, accM, accY, yieldTot, hasBase,
                   fbase, accFresh, ep, intents, eps>>
    /\ UNCHANGED ops

\* A settled redemption is claimed by its holders.
Claim(r) ==
    /\ phase = "idle" /\ payable[r] > 0
    /\ cash' = [cash EXCEPT ![r] = @ - payable[r]]
    /\ payable' = [payable EXCEPT ![r] = 0]
    /\ att' = [att EXCEPT !.fresh = FALSE]
    /\ UNCHANGED <<qty, px, units, reqs, clock, fees, ep, intents, eps>>
    /\ UNCHANGED ops

\* The write door: a rate moves only inside [0, ceiling].
RateChange ==
    /\ phase = "idle" /\ ops.rc < MaxRateChanges
    /\ ops' = [ops EXCEPT !.rc = @ + 1]
    /\ \E m \in 0..CeilM, y \in 0..CeilY :
        /\ <<m, y>> # <<rateM, rateY>>
        /\ rateM' = m /\ rateY' = y
    /\ UNCHANGED <<book, reqs, clock, att, accM, accY, paid, yieldTot, hasBase, fbase, accFresh,
                   ep, intents, eps>>

Next ==
    \/ Move \/ AttestFresh \/ AttestStale \/ Cut \/ Crash \/ Close \/ RateChange
    \/ \E r \in Rails :
        \/ SettleSend(r) \/ Resolve(r) \/ Book(r) \/ Crystallise(r) \/ Claim(r)
        \/ \E a \in SubAmts : Subscribe(r, a)
        \/ \E n \in RedAmts : Redeem(r, n)
        \/ \E y \in YieldAmts : YieldPaid(r, y)

Spec == Init /\ [][Next]_vars

(* ------------------------------------------------------------ invariants *)
TypeOK ==
    /\ phase \in {"idle", "open"}
    /\ \A r \in Rails : st[r] \in {"none", "todo", "confirmed", "dropped", "unknown", "booked"}
    /\ rateM \in 0..CeilM /\ rateY \in 0..CeilY
    /\ \A r \in Rails : units[r] >= 0 /\ payable[r] >= 0

\* In any epoch both rails settle at the same unit price: the epoch's one price.
UnitPriceOne ==
    \A r1, r2 \in Rails :
        (sPx[r1] > 0 /\ sPx[r2] > 0) => (sPx[r1] = sPx[r2] /\ sPx[r1] = cut.px)

\* A settlement does not move the value of a unit that was not part of it by a whole atom or
\* more (against the cut, in exact arithmetic: v_now > v_cut - 1), and the rounding is never in
\* the incoming holder's favour (cash taken >= units minted x price; paid <= burned x price).
NoDilution ==
    phase = "open" =>
        /\ \A r \in Rails : eTake[r] >= eMint[r] * cut.px /\ ePay[r] <= eBurn[r] * cut.px
        /\ U > 0 => BookNet * cut.u + cut.u * U > cut.trueBook * U

\* A FRESH attestation's gross is the book's holdings, excluding pending subscription cash, and
\* the fee base taken from it is the book's book_net, excluding pending cash.
PendingNotBook ==
    att.fresh => (att.book = Gross /\ (hasBase => fbase = BookNet))

\* units x unit_price <= book_net, and at the cut the difference is less than one atom per unit.
ConservedNet ==
    phase = "open" =>
        /\ U * cut.px <= BookNet
        /\ cut.trueBook - cut.u * cut.px < cut.u

\* No price, accrual or settlement uses a non-FRESH attestation, or one not later than a request
\* it settles.
FreshOnly ==
    /\ accFresh
    /\ phase = "open" => (cut.fresh /\ \A r \in Rails : sT[r] < cut.t)

\* A redemption pays out at most the free cash on its chain; it never causes a sell.
RedeemWithinCash ==
    /\ \A r \in Rails : qty[r] = InitQty[r]
    /\ \A r \in Rails : payable[r] <= cash[r]

\* Fees paid never exceed fees accrued; the yield share is bounded by yield actually paid
\* (no accrual from an unrealised gain).
FeeFromAccrual ==
    /\ paid <= accM + accY
    /\ accY * RateDen <= CeilY * yieldTot

\* An epoch settles at most once per rail, across crashes: on chain and in the ledger.
SettleOnce ==
    \A r \in Rails : landed[r] <= 1 /\ booked[r] <= 1

\* With both rates at zero (both ceilings empty), accrued fees are zero for ever.
ZeroRateZeroFee ==
    (CeilM = 0 /\ CeilY = 0) => (accM = 0 /\ accY = 0)

(* ------------------------------------------------------------- witnesses *)
\* Each W_ predicate is the negation of a condition that must be reachable: TLC must report it
\* violated.
W_cross == ~(\E r1, r2 \in Rails : r1 # r2 /\ eMint[r1] > 0 /\ eBurn[r2] > 0)
W_partial == ~(\E r \in Rails : phase = "open" /\ landed[r] = 1 /\ eBurn[r] > 0 /\ red[r].u > 0)
W_yield == ~(accY > 0)
W_unknown_booked == ~(\E r \in Rails : viaUnknown[r] /\ booked[r] = 1)
=============================================================================
