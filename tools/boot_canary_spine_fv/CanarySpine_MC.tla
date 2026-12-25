--------------------------- MODULE CanarySpine_MC ---------------------------
\* Model suite (formal specification): mutant operators and witness
\* predicates for CanarySpine. CanarySpine.tla is unchanged. Each CanarySpine_MC_*.cfg swaps one
\* definition through a TLC definition override (CONSTANT Op <- MutOp) and checks one
\* invariant. A witness W_x says "outcome x never happens"; TLC violating it shows x
\* is reachable, so the safety invariants are not vacuous.
EXTENDS CanarySpine

\* mutant live_ignores_canary: a live buy is allowed whatever the canary says.
MutLiveIgnoresCanary(a, live) == TRUE

\* mutant paper_blocked: paper is gated on the canary too (paper may always continue).
MutPaperBlocked(a, live) == a

W_live_buy == ~(is_live /\ live_buy_ok)
W_live_refused == ~(is_live /\ ~live_buy_ok)
=============================================================================
