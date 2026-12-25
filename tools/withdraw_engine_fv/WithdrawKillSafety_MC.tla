----------------------- MODULE WithdrawKillSafety_MC -----------------------
\* Model suite (formal specification): mutant operators and witness
\* predicates for WithdrawKillSafety. WithdrawKillSafety.tla is unchanged. Each WithdrawKillSafety_MC_*.cfg swaps one
\* definition through a TLC definition override (CONSTANT Op <- MutOp) and checks one
\* invariant. A witness W_x says "outcome x never happens"; TLC violating it shows x
\* is reachable, so the safety invariants are not vacuous.
EXTENDS WithdrawKillSafety

\* mutant policy_before_kill: the KEY_ABSENT policy branch is evaluated before the kill check.
MutPolicyBeforeKill(k, h) ==
    IF h THEN [refuse |-> FALSE, ok |-> TRUE]
    ELSE IF k THEN [refuse |-> TRUE, ok |-> FALSE]
    ELSE [refuse |-> FALSE, ok |-> TRUE]

W_refused == ~refuse
W_ok == ~ok
=============================================================================
