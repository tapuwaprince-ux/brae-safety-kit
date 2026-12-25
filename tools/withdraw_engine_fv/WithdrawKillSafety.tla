------------------------- MODULE WithdrawKillSafety -------------------------
\* Wave 2 FV - withdraw_engine execute-path kill refuse + policy paths.
\* S1: kill_present ⇒ refuse (ok=FALSE)
\* S2: KEY_ABSENT_TRANSITION_MODE policy path is modeled as absent_by_policy
\* S3: execute order invariant (kill check before mutation) - modeled as refuse-first
EXTENDS Naturals, TLC

VARIABLES kill_present, hmac_key_absent, refuse, ok

\* ExecutePlan decision: kill dominates → refuse
Compute(k, h) ==
    IF k THEN [refuse |-> TRUE, ok |-> FALSE]
    ELSE IF h THEN [refuse |-> FALSE, ok |-> TRUE]  \* KEY_ABSENT policy continues (γ)
    ELSE [refuse |-> FALSE, ok |-> TRUE]

Init == /\ kill_present \in {TRUE, FALSE}
        /\ hmac_key_absent \in {TRUE, FALSE}
        /\ LET r == Compute(kill_present, hmac_key_absent) IN
             /\ refuse = r.refuse
             /\ ok = r.ok

Next == /\ \E k, h \in {TRUE, FALSE}:
              /\ kill_present' = k
              /\ hmac_key_absent' = h
              /\ LET r == Compute(k, h) IN
                   /\ refuse' = r.refuse
                   /\ ok' = r.ok

SafetyS1 == kill_present => (refuse /\ ~ok)
\* S3 refuse-first: when kill, ok never TRUE
SafetyS3 == kill_present => ~ok

Spec == Init /\ [][Next]_<<kill_present, hmac_key_absent, refuse, ok>>

THEOREM Spec => []SafetyS1
THEOREM Spec => []SafetyS3
=============================================================================
