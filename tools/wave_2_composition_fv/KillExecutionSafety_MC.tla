----------------------- MODULE KillExecutionSafety_MC -----------------------
\* Model suite (formal specification): mutant operators and witness
\* predicates for KillExecutionSafety. KillExecutionSafety.tla is unchanged. Each KillExecutionSafety_MC_*.cfg swaps one
\* definition through a TLC definition override (CONSTANT Op <- MutOp) and checks one
\* invariant. A witness W_x says "outcome x never happens"; TLC violating it shows x
\* is reachable, so the safety invariants are not vacuous.
EXTENDS KillExecutionSafety

\* mutant withdraw_ignores_kill: withdraw never reads the kill gate.
MutWithdrawIgnoresKill(k) == TRUE

\* mutant mode_ignores_kill: execution mode never reads the kill gate.
MutModeIgnoresKill(k, t, e, c) ==
    IF c THEN "UNKNOWN"
    ELSE IF t \/ e THEN "LIVE"
    ELSE "PAPER"

W_live == mode /= "LIVE"
W_withdraw_refused == withdraw_ok
=============================================================================
