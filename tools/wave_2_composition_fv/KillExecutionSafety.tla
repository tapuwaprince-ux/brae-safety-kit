------------------------ MODULE KillExecutionSafety ------------------------
\* Wave 2 composition - kill_gate × executor_shim.get_execution_mode()
\* + secondary withdraw × kill_gate refuse.
\* Extends δ IsLiveMode.tla: kill_present dominates → mode ≠ LIVE.
EXTENDS Naturals, TLC

VARIABLES kill_present, execute_trims, enable_execution, config_exc, mode, withdraw_ok

ComputeMode(k, t, e, c) ==
    IF k THEN "PAPER"
    ELSE IF c THEN "UNKNOWN"
    ELSE IF t \/ e THEN "LIVE"
    ELSE "PAPER"

ComputeWithdrawOk(k) == ~k

Init == /\ kill_present \in {TRUE, FALSE}
        /\ execute_trims \in {TRUE, FALSE}
        /\ enable_execution \in {TRUE, FALSE}
        /\ config_exc \in {TRUE, FALSE}
        /\ mode = ComputeMode(kill_present, execute_trims, enable_execution, config_exc)
        /\ withdraw_ok = ComputeWithdrawOk(kill_present)

Next == /\ \E k, t, e, c \in {TRUE, FALSE}:
              /\ kill_present' = k
              /\ execute_trims' = t
              /\ enable_execution' = e
              /\ config_exc' = c
              /\ mode' = ComputeMode(k, t, e, c)
              /\ withdraw_ok' = ComputeWithdrawOk(k)

CompS1 == kill_present => mode /= "LIVE"
CompS2 == kill_present => ~withdraw_ok

Spec == Init /\ [][Next]_<<kill_present, execute_trims, enable_execution, config_exc, mode, withdraw_ok>>

THEOREM Spec => []CompS1
THEOREM Spec => []CompS2
=============================================================================
