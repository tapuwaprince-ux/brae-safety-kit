--------------------------- MODULE KillPresent_MC ---------------------------
\* Model suite (formal specification): mutant operators and witness
\* predicates for KillPresent. KillPresent.tla is unchanged. Each KillPresent_MC_*.cfg swaps one
\* definition through a TLC definition override (CONSTANT Op <- MutOp) and checks one
\* invariant. A witness W_x says "outcome x never happens"; TLC violating it shows x
\* is reachable, so the safety invariants are not vacuous.
EXTENDS KillPresent

\* mutant lock_ignored: only KILL is read; KILL.lock dropped from the artifact enum.
MutLockIgnored(k, l) == k

\* mutant always_present: a clean tree reads present (the gate can never clear).
MutAlwaysPresent(k, l) == TRUE

W_kill_present == ~kill_present
W_kill_absent == kill_present
=============================================================================
