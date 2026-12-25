---------------------------- MODULE WriteGate ----------------------------
\* Model SEC-WRITEGATE P1 - engine_config single-use write grants.
\* Model only. Does not write production data/engine_config.json.
\* Mirrors config write gate + config save:
\*   - a grant is {purpose, path set}, bound to its issuing thread/process,
\*     and spent on first presentation by its owner;
\*   - a write lands only for an owned, unspent grant, a cutover state on the
\*     purpose's allowlist, a diff inside the path set and no sacred path;
\*   - there is no environment allow and no ungranted write.
\* Mutant (cfg constant Mutant = "reusable_grant"): the gate forgets to spend
\* and to check spent. TLC must report SingleUse / OwnedUnspent violated.
\* design (7.9 item 8): P1 re-targeted at the journal. The REQUEST row is
\* appended before the write and single use is decided by the durable journal,
\* so it survives Restart (which loses the in-memory spent flags). Mutant
\* "journal_skipped": the gate trusts only the in-memory flag; after a Restart a
\* grant writes twice and TLC must report SingleUse violated.
\* policy-bounds (model B-2, B-3, B-6): a write carries a new value; the door
\* refuses a value outside the policy surface's bound (here Ceiling) in every
\* registry mode, and the `dial` purpose's grant is exactly the dial path {"d"}.
\* Mutant "bound_uses_old_value": the door bounds the stored value instead of
\* the new one; TLC must report WrittenInBounds violated. Mutant
\* "dial_grant_two_paths": issue lets a dial grant name a second path; TLC must
\* report DialOnePath violated.
EXTENDS Naturals, TLC, FiniteSets

CONSTANT Mutant

Purposes == {"crce_promote", "crce_rollback", "ppla_skim", "operator_restore", "item8", "pack_stamp", "dial"}
States   == {"PRE_CUTOVER", "OBSERVATION_ACTIVE", "OBSERVATION_STABLE", "UNKNOWN_REFUSE"}
Allowed(p) == IF p = "item8"
              THEN {"PRE_CUTOVER", "OBSERVATION_ACTIVE", "OBSERVATION_STABLE"}
              ELSE {"OBSERVATION_STABLE"}
Paths    == {"a", "b", "s"}
Sacred   == {"s"}
DialPaths == {"a"}      \* in a dial grant, "a" plays profit_taker.peak_slice.dial
Stored   == 1           \* every stored value is in bounds (the door never wrote one that is not)
Vals     == {1, 2}
Ceiling  == 1           \* the surface's bound: 2 is out of bounds
InBounds(v) == v <= Ceiling
GrantIds == {1, 2}
Holders  == {"owner", "thread", "child"}
NoGrant  == [issued |-> FALSE, purpose |-> "item8", paths |-> {}, spent |-> FALSE]

VARIABLES cutover, grants, writes, journal, restarts

vars == <<cutover, grants, writes, journal, restarts>>

TypeOK ==
    /\ cutover \in States
    /\ grants \in [GrantIds -> [issued : BOOLEAN, purpose : Purposes,
                                paths : SUBSET Paths, spent : BOOLEAN]]

Init ==
    /\ cutover \in States
    /\ grants = [g \in GrantIds |-> NoGrant]
    /\ writes = {}
    /\ journal = {}
    /\ restarts = 0

\* The cutover file can change at any time (operator ceremony / corruption).
SetState(s) ==
    /\ cutover' = s
    /\ UNCHANGED <<grants, writes, journal, restarts>>

\* engine_config_write_grant.issue: the dial grant is exactly the dial path.
DialSetOk(p, ps) ==
    IF p # "dial" THEN TRUE
    ELSE IF Mutant = "dial_grant_two_paths" THEN DialPaths \subseteq ps
    ELSE ps = DialPaths

Issue(g, p, ps) ==
    /\ ~grants[g].issued
    /\ ps # {}
    /\ DialSetOk(p, ps)
    /\ grants' = [grants EXCEPT ![g] = [issued |-> TRUE, purpose |-> p, paths |-> ps, spent |-> FALSE]]
    /\ UNCHANGED <<cutover, writes, journal, restarts>>

Owned(g, h) == grants[g].issued /\ h = "owner"
Usable(g, h) ==
    CASE Mutant = "reusable_grant"  -> Owned(g, h)
      [] Mutant = "journal_skipped" -> Owned(g, h) /\ ~grants[g].spent
      [] OTHER                      -> Owned(g, h) /\ ~grants[g].spent /\ g \notin journal
\* The bounds hook (config_registry.bounds_check -> policy_surface.check_write): every changed
\* leaf's NEW value is in bounds. The mutant checks the value already stored.
BoundOk(d, v) ==
    IF Mutant = "bound_uses_old_value" THEN InBounds(Stored)
    ELSE InBounds(v)
Passes(g, d, v) ==
    /\ cutover \in Allowed(grants[g].purpose)
    /\ d \cap Sacred = {}
    /\ d \subseteq grants[g].paths
    /\ BoundOk(d, v)

\* save_config(grant = g) presented by holder h with changed leaf paths d, each set to value v.
Attempt(g, h, d, v) ==
    /\ grants[g].issued
    /\ IF Usable(g, h)
       THEN /\ grants' = IF Mutant = "reusable_grant" THEN grants
                         ELSE [grants EXCEPT ![g].spent = TRUE]
            /\ journal' = IF Passes(g, d, v) THEN journal \cup {g} ELSE journal
            /\ writes' = IF Passes(g, d, v)
                         THEN writes \cup {[gid |-> g, holder |-> h, wasSpent |-> grants[g].spent,
                                            purpose |-> grants[g].purpose, paths |-> grants[g].paths,
                                            state |-> cutover, diff |-> d, epoch |-> restarts,
                                            journaled |-> g \in journal', val |-> v]}
                         ELSE writes
       ELSE UNCHANGED <<grants, writes, journal>>
    /\ UNCHANGED <<cutover, restarts>>

\* A restart loses every in-memory spent flag; the journal file survives.
Restart ==
    /\ restarts < 1
    /\ restarts' = restarts + 1
    /\ grants' = [g \in GrantIds |-> [grants[g] EXCEPT !.spent = FALSE]]
    /\ UNCHANGED <<cutover, writes, journal>>

\* save_config(grant = None): always refused, nothing written.
AttemptNoGrant(d) == UNCHANGED vars

Next ==
    \/ \E s \in States : SetState(s)
    \/ \E g \in GrantIds, p \in Purposes, ps \in SUBSET Paths : Issue(g, p, ps)
    \/ \E g \in GrantIds, h \in Holders, d \in (SUBSET Paths) \ {{}}, v \in Vals : Attempt(g, h, d, v)
    \/ \E d \in SUBSET Paths : AttemptNoGrant(d)
    \/ Restart

Spec == Init /\ [][Next]_vars

\* Every write had a valid, owned, unspent grant.
OwnedUnspent == \A w \in writes : w.holder = "owner" /\ (~w.wasSpent \/ Mutant = "journal_skipped")
\* A grant writes at most once (single use), across restarts.
SingleUse == \A w1, w2 \in writes : w1.gid = w2.gid => w1 = w2
\* Every write's request is in the journal (appended before the write).
JournalBeforeWrite == \A w \in writes : w.journaled
\* Every write was in an allowlisted state, inside the path set, and not sacred.
StateAllowed == \A w \in writes : w.state \in Allowed(w.purpose)
DiffInside == \A w \in writes : w.diff \subseteq w.paths
NoSacred == \A w \in writes : w.diff \cap Sacred = {}
\* UNKNOWN_REFUSE never writes. PRE_CUTOVER writes only through item8.
UnknownNeverWrites == \A w \in writes : w.state # "UNKNOWN_REFUSE"
PreCutoverItem8Only == \A w \in writes : w.state = "PRE_CUTOVER" => w.purpose = "item8"
\* policy-bounds: every written value is within its bound; dial writes touch only the dial path.
WrittenInBounds == \A w \in writes : InBounds(w.val)
DialOnePath == \A w \in writes : w.purpose = "dial" => w.diff \subseteq DialPaths
\* Writes are bounded by grants issued (no ungranted write).
WritesBounded == Cardinality(writes) <= Cardinality({g \in GrantIds : grants[g].issued})

THEOREM Spec => [](TypeOK /\ OwnedUnspent /\ SingleUse /\ StateAllowed /\ DiffInside
                   /\ NoSacred /\ UnknownNeverWrites /\ PreCutoverItem8Only /\ WritesBounded
                   /\ WrittenInBounds /\ DialOnePath)
=============================================================================
