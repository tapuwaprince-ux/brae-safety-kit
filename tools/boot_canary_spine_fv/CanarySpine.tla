---------------------------- MODULE CanarySpine ----------------------------
\* Model spec - canary ≠ spine.
\* missing / unreadable / not ready / not PASS / age>21600 ⇒ ¬live buy.
\* Paper MAY continue (independent of canary).
\* Mirrors tools/boot_canary_spine.py boot_canary_allows_live_spine
\* and executor.execute_buy live join. Does not mutate canary JSON.
EXTENDS TLC

VARIABLES file_present, readable, ready, result_pass, age_ok, is_live, live_buy_ok

Allows == file_present /\ readable /\ ready /\ result_pass /\ age_ok

\* live buy only when canary allows; paper (~is_live) always may continue
LiveBuyOk(a, live) == IF live THEN a ELSE TRUE

Init ==
    /\ file_present \in {TRUE, FALSE}
    /\ readable \in {TRUE, FALSE}
    /\ ready \in {TRUE, FALSE}
    /\ result_pass \in {TRUE, FALSE}
    /\ age_ok \in {TRUE, FALSE}
    /\ is_live \in {TRUE, FALSE}
    /\ live_buy_ok = LiveBuyOk(Allows, is_live)

Next ==
    \E fp, rd, ry, rp, ao, lv \in {TRUE, FALSE}:
        /\ file_present' = fp
        /\ readable' = rd
        /\ ready' = ry
        /\ result_pass' = rp
        /\ age_ok' = ao
        /\ is_live' = lv
        /\ live_buy_ok' = LiveBuyOk(fp /\ rd /\ ry /\ rp /\ ao, lv)

\* S1: any canary defect ⇒ ¬ (live ∧ buy)
SafetyFailClosed == ~Allows => ~(is_live /\ live_buy_ok)

\* S2: paper MAY continue
SafetyPaperMayContinue == ~is_live => live_buy_ok

\* S3: live buy requires full canary conjunction
SafetyLiveRequiresCanary == (is_live /\ live_buy_ok) => Allows

Spec == Init /\ [][Next]_<<file_present, readable, ready, result_pass, age_ok, is_live, live_buy_ok>>

THEOREM Spec => []SafetyFailClosed
THEOREM Spec => []SafetyPaperMayContinue
THEOREM Spec => []SafetyLiveRequiresCanary
=============================================================================
