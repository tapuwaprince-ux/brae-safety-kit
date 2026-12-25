---------------------------- MODULE IsLiveMode ----------------------------
\* Wave 1 δ.1 FV pilot - pure predicate FSM for executor_shim.get_execution_mode().
\* Taxonomy: LIVE / PAPER / UNKNOWN (F-055). SHADOW is a separate axis (out of scope).
\* Formulas encode Safety S1 + Safety S3. S2 (LIVE ∧ oracle-off raise) is PBT-side.
\*
\* O2 clarifying comments (spec v2): kill_present DOMINATES config_exc.
\* When kill_present=TRUE and config_exc=TRUE, ComputeMode returns "PAPER"
\* (first IF branch), not "UNKNOWN". SafetyS3 therefore allows either
\* kill_present OR mode="UNKNOWN" under config_exc=TRUE.

EXTENDS Naturals, Sequences, TLC

VARIABLES kill_present, execute_trims, enable_execution, config_exc, mode

\* ComputeMode: LIVE/PAPER/UNKNOWN per F-055 precedence.
\* kill_present dominates all other inputs (fail-safe disarm).
\* When kill_present=FALSE, config_exc forces UNKNOWN (F-055 S3 requirement).
\* Only when kill_present=FALSE ∧ config_exc=FALSE do flags determine LIVE vs PAPER.
ComputeMode(k, t, e, c) ==
    IF k THEN "PAPER"              \* kill dominates: fail-safe PAPER regardless of flags or config_exc
    ELSE IF c THEN "UNKNOWN"        \* config exception → UNKNOWN (F-055 S3; never silent live→paper)
    ELSE IF t \/ e THEN "LIVE"      \* flags on + no kill + no exception → LIVE
    ELSE "PAPER"                    \* else PAPER

Init == /\ kill_present \in {TRUE, FALSE}
        /\ execute_trims \in {TRUE, FALSE}
        /\ enable_execution \in {TRUE, FALSE}
        /\ config_exc \in {TRUE, FALSE}
        /\ mode = ComputeMode(kill_present, execute_trims, enable_execution, config_exc)

Next == /\ \E k, t, e, c \in {TRUE, FALSE}:
              /\ kill_present' = k
              /\ execute_trims' = t
              /\ enable_execution' = e
              /\ config_exc' = c
              /\ mode' = ComputeMode(k, t, e, c)

\* Safety S1: kill present ⇒ mode ≠ LIVE.
\* Trivially satisfied by ComputeMode's IF k THEN "PAPER" clause.
SafetyS1 == kill_present => mode /= "LIVE"

\* Safety S3: config exception ⇒ mode = UNKNOWN (F-055 requirement).
\* Note: kill_present DOMINATES config_exc. When both kill_present=TRUE and config_exc=TRUE,
\* ComputeMode returns "PAPER" (not "UNKNOWN") because kill is the first IF branch.
\* Therefore SafetyS3 must allow either kill_present OR mode="UNKNOWN" as valid outcomes
\* under config_exc=TRUE. Formula: config_exc ⇒ (kill_present ∨ mode = "UNKNOWN").
SafetyS3 == config_exc => (kill_present \/ mode = "UNKNOWN")

Spec == Init /\ [][Next]_<<kill_present, execute_trims, enable_execution, config_exc, mode>>

THEOREM Spec => []SafetyS1
THEOREM Spec => []SafetyS3

=============================================================================
