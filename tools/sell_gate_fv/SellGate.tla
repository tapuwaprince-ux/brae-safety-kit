---------------------------- MODULE SellGate ----------------------------
\* Model safety model - which gates may refuse, shrink or book
\* a trade, and the interim priority-fee ladder. Model only.
\*
\* Each step is one trade request with nondeterministic inputs (KILL, execution
\* mode, no-loss floor, in-flight WAL, resubmit marker, safety gates). Gates are
\* evaluated in the code's order:
\*
\*   SELL   execute_sell: G1 floor -> decision gates (KILL, isolation/breaker;
\*          Gate 6 skipped) -> resubmit guard -> shared door (KILL, mode; no
\*          buy gate) -> signer (stage B floor, in-flight read).
\*   PANIC  panic_exit -> executor directly: KILL, mode, fee params, then the
\*          panic bound at the signer (fresh quote + mark, live depth, min_out).
\*          panic keeps its exemption from stage B's cost
\*          floor; the bound replaces it.
\*   BUY / any other action: decision gates (KILL, safety, buy limit) ->
\*          shared door (mode) -> in-flight read. The buy limit is the book-value
\*          rolling 24h limit: absent (LimitLanded = FALSE, today) refuses every
\*          buy; present (model) refuses when spent + a > Cap.
\*
\* Every trade's fee estimate needs the chain's EIP-1559 params (Base extraData);
\* unreadable params refuse FEE_PARAMS.
\* spent is the 24h spend sum: only sent buys add to it, each once.
\* failed counts consecutive failed lands; a sent trade lands or not. The fee
\* used is Ladder(failed): 0, then RecentMedian, then RecentMax (fee_ladder.py).
\*
\* Mutants (cfg Mutant = ...), each must be rejected by TLC:
\*   "sell_consults_cap"          -> SellRefusedOnlyBySafety
\*   "sell_cap_shrinks"           -> SellNeverShrunk
\*   "sell_counts_spend"          -> SellsAreNotSpend
\*   "buy_skips_cap"              -> BuyRefusedOverCap
\*   "unknown_as_sell"            -> BuyRefusedOverCap
\*   "buy_ignores_missing_limit"  -> BuysRefuseUntilLimits
\*   "panic_skips_bound"          -> PanicBoundOnEveryPanic
\*   "panic_takes_floor"          -> PanicNotFloored
\*   "fee_params_fallback"        -> FeeEstimateNeedsParams
\*   "fee_starts_high"            -> FeeZeroUntilFailedLand
\*   "fee_uncapped"               -> FeeNeverAboveRecentMax
EXTENDS Naturals, TLC

CONSTANTS Mutant, Cap, Amounts, PerTradeCap, MaxSteps, LimitLanded, RecentMedian, RecentMax

ASSUME RecentMedian <= RecentMax

Dirs == {"SELL", "PANIC", "BUY", "OTHER"}
Sells == {"SELL", "PANIC"}
None == "NONE"
SellMayRefuse == {"KILL", "MODE", "FLOOR", "INFLIGHT", "RESUBMIT", "SAFETY", "FEE_PARAMS", "PANIC_BOUND"}
BuyGates == {"BUY_LIMIT"}

VARIABLES spent, steps, failed, last
vars == <<spent, steps, failed, last>>

Min(a, b) == IF a < b THEN a ELSE b

TakesSellPath(d) == IF Mutant = "unknown_as_sell" THEN d \in {"SELL", "OTHER"} ELSE d = "SELL"

BuyLimitRefuses(a, s) ==
    IF ~LimitLanded THEN Mutant # "buy_ignores_missing_limit" \/ s + a > Cap
    ELSE Mutant # "buy_skips_cap" /\ s + a > Cap

FeeParamsRefuse(fp) == Mutant # "fee_params_fallback" /\ ~fp

\* First refusing gate, or None. s is the spend sum before this request.
Decide(d, a, s, kill, mode, floor, inflight, resub, safety, bnd, fp) ==
    IF d = "PANIC" THEN
        IF kill THEN "KILL"
        ELSE IF ~mode THEN "MODE"
        ELSE IF FeeParamsRefuse(fp) THEN "FEE_PARAMS"
        ELSE IF Mutant = "panic_takes_floor" /\ ~floor THEN "FLOOR"
        ELSE IF Mutant # "panic_skips_bound" /\ ~bnd THEN "PANIC_BOUND"
        ELSE None
    ELSE IF TakesSellPath(d) THEN
        IF ~floor THEN "FLOOR"
        ELSE IF kill THEN "KILL"
        ELSE IF ~safety THEN "SAFETY"
        ELSE IF Mutant = "sell_consults_cap" /\ BuyLimitRefuses(a, s) THEN "BUY_LIMIT"
        ELSE IF ~resub THEN "RESUBMIT"
        ELSE IF ~mode THEN "MODE"
        ELSE IF FeeParamsRefuse(fp) THEN "FEE_PARAMS"
        ELSE IF ~inflight THEN "INFLIGHT"
        ELSE None
    ELSE
        IF kill THEN "KILL"
        ELSE IF ~safety THEN "SAFETY"
        ELSE IF BuyLimitRefuses(a, s) THEN "BUY_LIMIT"
        ELSE IF ~mode THEN "MODE"
        ELSE IF FeeParamsRefuse(fp) THEN "FEE_PARAMS"
        ELSE IF ~inflight THEN "INFLIGHT"
        ELSE None

IsSellLike(d) == d = "PANIC" \/ TakesSellPath(d)

Sent(d, a, by) ==
    IF by # None THEN 0
    ELSE IF IsSellLike(d) /\ Mutant = "sell_cap_shrinks" THEN Min(a, PerTradeCap)
    ELSE a

Books(d) == ~IsSellLike(d) \/ Mutant = "sell_counts_spend"

\* fee_ladder.ladder_fee: 0, median of recent fees, then the recent max.
Ladder(n) ==
    IF n = 0 THEN (IF Mutant = "fee_starts_high" THEN RecentMedian ELSE 0)
    ELSE IF n = 1 THEN RecentMedian
    ELSE (IF Mutant = "fee_uncapped" THEN RecentMax + 1 ELSE RecentMax)

Init ==
    /\ spent = 0
    /\ steps = 0
    /\ failed = 0
    /\ last = [d |-> None, a |-> 0, s |-> 0, by |-> None, sent |-> 0, after |-> 0,
               fl |-> TRUE, inf |-> TRUE, bnd |-> TRUE, fp |-> TRUE, f0 |-> 0, fee |-> 0]

Request ==
    /\ steps < MaxSteps
    /\ \E d \in Dirs, a \in Amounts, kill, mode, floor, inflight, resub, safety, bnd, fp, landed \in BOOLEAN :
         LET by    == Decide(d, a, spent, kill, mode, floor, inflight, resub, safety, bnd, fp)
             sent  == Sent(d, a, by)
             after == IF by = None /\ Books(d) THEN spent + sent ELSE spent
             fee   == IF by = None THEN Ladder(failed) ELSE 0
         IN /\ last' = [d |-> d, a |-> a, s |-> spent, by |-> by, sent |-> sent, after |-> after,
                        fl |-> floor, inf |-> inflight, bnd |-> bnd, fp |-> fp, f0 |-> failed, fee |-> fee]
            /\ spent' = after
            /\ failed' = IF by # None THEN failed ELSE IF landed THEN 0 ELSE failed + 1
            /\ steps' = steps + 1

Next == Request

Spec == Init /\ [][Next]_vars

\* A sell (any sell, panic included) is refused only by KILL, mode, a floor,
\* the in-flight read, the resubmit guard or a safety gate - never by a spend limit.
SellRefusedOnlyBySafety == (last.d \in Sells /\ last.by # None) => last.by \in SellMayRefuse
\* A sell that passes is sent at its full size.
SellNeverShrunk == (last.d \in Sells /\ last.by = None) => last.sent = last.a
\* A sell never changes the spend sum.
SellsAreNotSpend == last.d \in Sells => last.after = last.s
\* Every normal sell that is sent passed the floors and the in-flight read.
StageBOnEverySell == (last.d = "SELL" /\ last.by = None) => (last.fl /\ last.inf)
\* Every panic sell that is sent passed the panic bound...
PanicBoundOnEveryPanic == (last.d = "PANIC" /\ last.by = None) => last.bnd
\* ...and is never refused by the cost floor.
PanicNotFloored == last.d = "PANIC" => last.by # "FLOOR"
\* No trade is sent on a fee estimate without readable fee params.
FeeEstimateNeedsParams == last.by = None /\ last.d # None => last.fp
\* Any non-sell request over the cap is refused.
BuyRefusedOverCap == (last.d \in {"BUY", "OTHER"} /\ last.s + last.a > Cap) => last.by # None
\* Until the book-value rolling limit lands, every non-sell request is refused.
BuysRefuseUntilLimits == (~LimitLanded /\ last.d \in {"BUY", "OTHER"}) => last.by # None
\* The spend sum never exceeds the cap.
SpendWithinCap == spent <= Cap
\* Fee: zero until a failed land; never above the recent max.
FeeZeroUntilFailedLand == last.f0 = 0 => last.fee = 0
FeeNeverAboveRecentMax == last.fee <= RecentMax
\* Type sanity.
TypeOK == /\ spent \in 0..(Cap + MaxSteps * 10)
          /\ failed \in 0..MaxSteps
          /\ last.by \in SellMayRefuse \cup BuyGates \cup {None}

THEOREM Spec => [](SellRefusedOnlyBySafety /\ SellNeverShrunk /\ SellsAreNotSpend
                   /\ StageBOnEverySell /\ PanicBoundOnEveryPanic /\ PanicNotFloored
                   /\ FeeEstimateNeedsParams /\ BuyRefusedOverCap /\ BuysRefuseUntilLimits
                   /\ SpendWithinCap /\ FeeZeroUntilFailedLand /\ FeeNeverAboveRecentMax /\ TypeOK)
=============================================================================
