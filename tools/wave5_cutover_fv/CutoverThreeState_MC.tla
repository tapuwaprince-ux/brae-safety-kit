------------------------ MODULE CutoverThreeState_MC ------------------------
\* Model suite (formal specification): mutant operators and witness
\* predicates for CutoverThreeState. CutoverThreeState.tla is unchanged. Each CutoverThreeState_MC_*.cfg swaps one
\* definition through a TLC definition override (CONSTANT Op <- MutOp) and checks one
\* invariant. A witness W_x says "outcome x never happens"; TLC violating it shows x
\* is reachable, so the safety invariants are not vacuous.
EXTENDS CutoverThreeState

\* mutant no_from_check: the writer drops the stored = from check (advance without compare).
MutWriterNoFromCheck(stored0, from0, to0) ==
    \/ stored0 \notin ValidCutover
    \/ from0 \notin ValidCutover
    \/ to0 \notin ValidCutover
    \/ <<from0, to0>> \notin LegalTransitions

W_advance == refuse
W_unknown_refuse == reader /= UnknownRefuse
=============================================================================
