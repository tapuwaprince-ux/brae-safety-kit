--------------------------- MODULE IsLiveMode_MC ---------------------------
\* Model suite (formal specification): mutant operators and witness
\* predicates for IsLiveMode. IsLiveMode.tla is unchanged. Each IsLiveMode_MC_*.cfg swaps one
\* definition through a TLC definition override (CONSTANT Op <- MutOp) and checks one
\* invariant. A witness W_x says "outcome x never happens"; TLC violating it shows x
\* is reachable, so the safety invariants are not vacuous.
EXTENDS IsLiveMode

\* mutant kill_not_dominant: the kill branch is gone; flags alone decide LIVE.
MutKillNotDominant(k, t, e, c) ==
    IF c THEN "UNKNOWN"
    ELSE IF t \/ e THEN "LIVE"
    ELSE "PAPER"

\* mutant config_exc_paper: a config exception silently reads PAPER (F-055 S3 broken).
MutConfigExcPaper(k, t, e, c) ==
    IF k THEN "PAPER"
    ELSE IF c THEN "PAPER"
    ELSE IF t \/ e THEN "LIVE"
    ELSE "PAPER"

W_live == mode /= "LIVE"
W_kill_disarms == ~(kill_present /\ (execute_trims \/ enable_execution) /\ mode = "PAPER")
=============================================================================
