---------------------------- MODULE CutoverThreeState ----------------------------
\* Model spec - cutover 3-state reader + legal writer transitions.
\* Fixture-only model. MUST NOT call production advance_cutover.
\* Mirrors tools/wave5_cutover_state.py VALID_CUTOVER / LEGAL_TRANSITIONS /
\* UNKNOWN_REFUSE reader + advance_cutover refuse table.
EXTENDS TLC

ValidCutover == {"PRE_CUTOVER", "OBSERVATION_ACTIVE", "OBSERVATION_STABLE"}
UnknownRefuse == "UNKNOWN_REFUSE"
\* Extra stored values to prove reader never silent-maps garbage to PRE_CUTOVER.
StoredStates == ValidCutover \union {"GARBAGE", "", "UNKNOWN"}
LegalTransitions == {<<"PRE_CUTOVER", "OBSERVATION_ACTIVE">>,
                     <<"OBSERVATION_ACTIVE", "OBSERVATION_STABLE">>}

VARIABLES stored, reader, fromState, toState, refuse, dest

Read(s) == IF s \in ValidCutover THEN s ELSE UnknownRefuse

WriterRefuse(stored0, from0, to0) ==
    \/ stored0 \notin ValidCutover
    \/ from0 \notin ValidCutover
    \/ to0 \notin ValidCutover
    \/ <<from0, to0>> \notin LegalTransitions
    \/ stored0 # from0

Init ==
    /\ stored \in StoredStates
    /\ reader = Read(stored)
    /\ fromState \in StoredStates
    /\ toState \in StoredStates
    /\ refuse = WriterRefuse(stored, fromState, toState)
    /\ dest = IF refuse THEN stored ELSE toState

Next ==
    \E s, f, t \in StoredStates:
        /\ stored' = s
        /\ reader' = Read(s)
        /\ fromState' = f
        /\ toState' = t
        /\ refuse' = WriterRefuse(s, f, t)
        /\ dest' = IF WriterRefuse(s, f, t) THEN s ELSE t

\* S1: invalid stored enum ⇒ UNKNOWN_REFUSE (never silent PRE_CUTOVER)
SafetyReaderUnknown == (stored \notin ValidCutover) => reader = UnknownRefuse
SafetyReaderValid == (stored \in ValidCutover) => reader = stored
SafetyNoSilentPre == reader # "PRE_CUTOVER" \/ stored = "PRE_CUTOVER"

\* S2: illegal pair / unknown enum / from-mismatch / current unknown ⇒ refuse
SafetyIllegalRefuse ==
    (~(<<fromState, toState>> \in LegalTransitions)
     \/ fromState \notin ValidCutover
     \/ toState \notin ValidCutover
     \/ stored \notin ValidCutover
     \/ stored # fromState) => refuse

\* S3: legal pair from matching current valid state ⇒ accept and dest = to
SafetyLegalAdvance ==
    (stored \in ValidCutover
     /\ fromState = stored
     /\ <<fromState, toState>> \in LegalTransitions)
        => (~refuse /\ dest = toState)

\* S4: refuse ⇒ dest unchanged (no write)
SafetyRefuseNoWrite == refuse => dest = stored

Spec == Init /\ [][Next]_<<stored, reader, fromState, toState, refuse, dest>>

THEOREM Spec => []SafetyReaderUnknown
THEOREM Spec => []SafetyReaderValid
THEOREM Spec => []SafetyNoSilentPre
THEOREM Spec => []SafetyIllegalRefuse
THEOREM Spec => []SafetyLegalAdvance
THEOREM Spec => []SafetyRefuseNoWrite
=============================================================================
