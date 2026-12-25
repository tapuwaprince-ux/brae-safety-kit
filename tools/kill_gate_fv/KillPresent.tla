---------------------------- MODULE KillPresent ----------------------------
\* Wave 2 FV - pure predicate for kill_gate.is_kill_present().
\* Artifacts: KILL, KILL.lock (exhaustive enum). Any present ⇒ kill_present=TRUE.
EXTENDS Naturals, TLC

VARIABLES kill_file, kill_lock, kill_present

ComputeKill(k, l) == k \/ l

Init == /\ kill_file \in {TRUE, FALSE}
        /\ kill_lock \in {TRUE, FALSE}
        /\ kill_present = ComputeKill(kill_file, kill_lock)

Next == /\ \E k, l \in {TRUE, FALSE}:
              /\ kill_file' = k
              /\ kill_lock' = l
              /\ kill_present' = ComputeKill(k, l)

\* S1: any artifact ⇒ kill_present
SafetyS1 == (kill_file \/ kill_lock) => kill_present

\* S2: no artifacts ⇒ ¬kill_present
SafetyS2 == (~kill_file /\ ~kill_lock) => ~kill_present

Spec == Init /\ [][Next]_<<kill_file, kill_lock, kill_present>>

THEOREM Spec => []SafetyS1
THEOREM Spec => []SafetyS2
=============================================================================
