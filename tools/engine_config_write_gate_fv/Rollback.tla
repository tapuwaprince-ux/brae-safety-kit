---------------------------- MODULE Rollback ----------------------------
\* Model P2 - CRCE rollback as a one-axis compare-and-set (A3).
\* Model only. Mirrors crce_apply_routes.post_crce_rollback + set_value(expect=):
\*   - expired (refuse 409) when now >= expiry or the expiry is missing/bad;
\*   - conflict (refuse 409) when the live value is not the promoted value;
\*   - otherwise the value goes back to value_from as a new, higher generation.
\* Other writers (item8) may change the same axis at any time.
\* Mutant (cfg Mutant = "gt"): expiry test uses > instead of >=, so a rollback
\* at exactly now = expiry lands. TLC must report RefuseAtExpiry violated.
EXTENDS Naturals, TLC

CONSTANTS Mutant, W, MaxT, MaxGen

Values == {0, 1, 2}
NoExp  == 1000                  \* missing or unparseable expiry
States == {"NONE", "UNDO", "ROLLED_BACK"}

VARIABLES now, gen, value, cer, rbs

vars == <<now, gen, value, cer, rbs>>

Init ==
    /\ now = 0
    /\ gen = 0
    /\ value = 0
    /\ cer = [state |-> "NONE", from |-> 0, to |-> 0, exp |-> NoExp]
    /\ rbs = {}

\* CRCE promote: SHADOW -> LIVE -> UNDO_WINDOW with an expiry (or a bad one).
Promote(v, e) ==
    /\ cer.state # "UNDO"
    /\ v # value
    /\ gen < MaxGen
    /\ cer' = [state |-> "UNDO", from |-> value, to |-> v, exp |-> e]
    /\ value' = v
    /\ gen' = gen + 1
    /\ UNCHANGED <<now, rbs>>

\* Another granted writer changes the same axis.
OtherWrite(v) ==
    /\ v # value
    /\ gen < MaxGen
    /\ value' = v
    /\ gen' = gen + 1
    /\ UNCHANGED <<now, cer, rbs>>

Tick ==
    /\ now < MaxT
    /\ now' = now + 1
    /\ UNCHANGED <<gen, value, cer, rbs>>

Expired == \/ cer.exp = NoExp
           \/ IF Mutant = "gt" THEN now > cer.exp ELSE now >= cer.exp

Rollback ==
    /\ cer.state = "UNDO"
    /\ IF Expired \/ value # cer.to
       THEN UNCHANGED vars                                   \* 409, nothing written
       ELSE /\ value' = cer.from
            /\ gen' = gen + 1
            /\ cer' = [cer EXCEPT !.state = "ROLLED_BACK"]
            /\ rbs' = rbs \cup {[t |-> now, exp |-> cer.exp, before |-> value, to |-> cer.to,
                                 g0 |-> gen, g1 |-> gen + 1]}
            /\ UNCHANGED now

Next ==
    \/ \E v \in Values, e \in ((0..(MaxT + W)) \cup {NoExp}) : Promote(v, e)
    \/ \E v \in Values : OtherWrite(v)
    \/ Tick
    \/ Rollback

Spec == Init /\ [][Next]_vars

TypeOK == /\ now \in 0..MaxT /\ gen \in 0..(MaxGen + 1) /\ value \in Values /\ cer.state \in States
\* Refusal at now >= expiry (and with no valid expiry) holds.
RefuseAtExpiry == \A r \in rbs : r.exp # NoExp /\ r.t < r.exp
\* Compare-and-set holds: a rollback only replaces the promoted value.
CompareAndSet == \A r \in rbs : r.before = r.to
\* A rollback raises the generation.
RollbackRaisesGen == \A r \in rbs : r.g1 > r.g0
\* The generation is monotonic across every step.
GenMonotonic == [][gen' >= gen]_vars

THEOREM Spec => [](TypeOK /\ RefuseAtExpiry /\ CompareAndSet /\ RollbackRaisesGen) /\ GenMonotonic
=============================================================================
