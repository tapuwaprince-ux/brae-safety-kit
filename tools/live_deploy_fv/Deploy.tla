---------------------------- MODULE Deploy ----------------------------
\* Push-equals-live deploy (tools/live_deploy.py) with live reconcile
\* (the specification §7.2). Model only.
\*
\* Paths: r1 (release file the release changes), r2 (release file the release
\* removes), c (live_config; the desk writes it), h (held: LIVE-only bytes, ruling
\* PENDING until imported), s (sacred / live_state: never written).
\* Two deployers race for one LIVE tree. Time is coarse ticks; Blocked are the CR
\* cycle windows (P3: no forward write in a window or past the budget; restores
\* wait the window out).
\*
\* Deploy, as built: lock -> recover an unfinished journal -> plan by the overwrite
\* rule -> phase 1 (siblings) -> phase 2 compare-and-swap per path -> activate
\* (installed ledger; the manifest is the release's, and activate() verifies LIVE
\* against it) -> health (H4 identity; verify: release paths equal) -> LIVE_OK, or
\* rollback: restore written files by compare-and-swap, re-point current, restore
\* removed files, re-check -> ROLLED_BACK / EMERGENCY. An anomaly (neither old nor
\* new bytes) stops with EMERGENCY and changes nothing more.
\*
\* Environment (no fairness): OperatorEdit (any time, incl. phase 2),
\* HandRollback (r1 back to an older committed version), DeskWrite (c; only when
\* the pipeline lock is free), Crash (any critical step; the flock is released),
\* ImportToMain (h's LIVE bytes reach main; the next release drops the held entry),
\* DropHeld (a release drops the held entry without importing), a second deployer.
\*
\* Bytes vs content. Contents carry who made them: e, older_op, d1 and hx are
\* operator or desk bytes; Bytes(older_op) equals a committed version ("older").
\* The deploy decides on bytes, as the code does with blob ids. NoSilentLoss judges
\* content: operator/desk content is safe only on LIVE or imported into main
\* (rulings are not modelled); the tool's kept copies (replaced/removed) count only
\* for content the tool installed. This is how the model states decision 1(a):
\* without the installed check a hand rollback would be swapped into replaced/.
\*
\* Health is observed, not assumed (M6.1-1, M6.1-2, M6.1-4). hb models the running bridge and the
\* supervisor: hb.b0 is what the bridge of the old release reports in /api/health ("none": A's bridge
\* has no release field; "old": a B9 bridge). A restart onto the new release brings a bridge that
\* reports "new" unless it is stuck (keeps the running one); a restart onto the restored tree brings
\* a bridge that reports what the bridge of those bytes reported at the baseline. The deploy journals
\* the running bridge's answer before its first write (hb.pbr). The supervisor is a tick job: each restart's tick either succeeds or not (no fairness).
\* LIVE_OK needs H2 (the bridge reports "new") and H3 (a tick after the restart). The rollback
\* re-check needs H3 and H2 by the journaled baseline (#68 r1 rollback_h2_ok): a bridge reporting
\* the previous sha ("old") always passes; otherwise exactly the baseline, and an unreachable
\* baseline ("unreach": no bridge answered before the first write; modelled on the first deploy
\* only, while the old release's bridge runs) accepts a bridge answering without release ("none").
\* With H3 and that H2 true the run must end ROLLED_BACK (RollbackNotFalseEmergency). Mutants:
\* rb_h2_expects_release (pre-M6.1-1: only the previous sha), rb_h2_expects_new (the new release),
\* rb_h2_unreachable_exact (pre-r1: an unreachable baseline must be matched exactly).
\*
\* Properties over runs (ReleaseExact, OneReleaseAtRest, SwapIsCAS, ...) use
\* history flags set at the transition where the run's outcome is decided; each
\* witness is a flag that a reachable outcome sets.
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Mutant, D, MaxT, Blocked, Budget, MaxEdits, MaxCrash

R1 == "r1"
R2 == "r2"
C == "c"
H == "h"
S == "s"
Paths == {R1, R2, C, H, S}
RelPaths == {R1, R2, H}
Runtime == {R1, R2}
OpContent == {"e", "older_op", "d1", "hx"}
Vers == {"old", "new"}
Terminal == {"LIVE_OK", "ROLLED_BACK", "EMERGENCY", "REFUSED", "BUSY"}
Critical == {"recover", "plan", "phase1", "swap", "health", "rollback", "restore"}

Bytes(x) == IF x = "older_op" THEN "older" ELSE x

VARIABLES now, pc, tstart, lock, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp,
          plan, exp, swapped, copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit, hb

vars == <<now, pc, tstart, lock, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp,
          plan, exp, swapped, copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit, hb>>

OldRel == [r1 |-> "o1", r2 |-> "o2", c |-> "c0", h |-> "hx", s |-> "s0"]
NewRel == [r1 |-> "n1", r2 |-> "none", c |-> relC, h |-> "nh", s |-> "s0"]
Rel(v) == IF v = "new" THEN NewRel ELSE OldRel
InWindow(t) == IF Mutant = "skip_window" THEN FALSE ELSE t \in Blocked
GoOK(t) == \A k \in t..(t + Budget) : ~InWindow(k)

NoViol == [cfg |-> FALSE, cas |-> FALSE, win |-> FALSE, relExact |-> FALSE, oneRest |-> FALSE,
           refusedWrote |-> FALSE, kill |-> FALSE]
NoWit == [edit |-> FALSE, crashOld |-> FALSE, crashNew |-> FALSE, import |-> FALSE, drift |-> FALSE,
          held |-> FALSE]

Init ==
    /\ now = 0
    /\ pc = [d \in D |-> "idle"]
    /\ tstart = [d \in D |-> 0]
    /\ lock = 0
    /\ live = OldRel
    /\ relC \in {"c0", "c1"}
    /\ inst = OldRel                                 \* adopted: h kept_live, seed of c = c0
    /\ cur = "old"
    /\ manifest = [v \in Vers |-> IF v = "old" THEN [f \in Runtime |-> OldRel[f]] ELSE [f \in Runtime |-> "none"]]
    /\ hist = [f \in Paths |-> CASE f = R1 -> {"older", "o1", "n1"}
                                [] f = R2 -> {"o2"}
                                [] f = C  -> {"c0", "c1"}
                                [] f = H  -> {"nh"}
                                [] OTHER  -> {"s0"}]
    /\ heldP = TRUE
    /\ seen = {<<f, OldRel[f]>> : f \in Paths}
    /\ kept = {}
    /\ imp = FALSE
    /\ plan = [f \in Paths |-> "none"]
    /\ exp = OldRel
    /\ swapped = {}
    /\ copy = [f \in Paths |-> "none"]
    /\ journal = "DONE"
    /\ casKept = {}
    /\ dw = {}
    /\ edits = 0
    /\ desk = 0
    /\ crashes = 0
    /\ runW = [d \in D |-> FALSE]
    /\ rec = [d \in D |-> FALSE]
    /\ casInfo = <<"none", "none">>
    /\ viol = NoViol
    /\ wit = NoWit
    /\ hb \in {[b0 |-> b, run |-> b, pbr |-> "unset", fe |-> FALSE, okH2 |-> TRUE] : b \in {"none", "old"}}

Mutating == {f \in Paths : plan[f] \in {"write", "remove", "create"}}
Verified(v) == \A f \in Runtime : manifest[v][f] = "none" \/ live[f] = manifest[v][f]
Busy == \E d \in D : pc[d] \in Critical

\* ---------------------------------------------------------------- the overwrite rule (§3)
Act(f) ==
    LET L == live[f]
        R == NewRel[f]
        I == inst[f]
    IN CASE f = S -> "none"
         [] f = H /\ heldP -> IF L = "hx" THEN "hold" ELSE "refuse"
         [] f = C -> IF L = R THEN "none"
                     ELSE IF Bytes(L) \in hist[C] THEN "write"
                     ELSE IF Mutant = "config_clobber" THEN "write"
                     ELSE IF R = "c0" THEN "keep" ELSE "refuse"
         [] OTHER -> IF Bytes(L) = Bytes(R) THEN "none"
                     ELSE IF R = "none" THEN (IF Bytes(L) = Bytes(I) THEN "remove" ELSE "refuse")
                     ELSE IF L = "none" THEN "create"
                     ELSE IF (Bytes(L) = Bytes(I) \/ Mutant = "no_installed_check")
                             /\ (Bytes(L) \in hist[f] \/ Mutant = "overwrite_unknown") THEN "write"
                     ELSE "refuse"

\* ---------------------------------------------------------------- run outcomes (history flags)
ExactTree(t) == \A f \in RelPaths : (f = H /\ heldP) \/ Bytes(t[f]) = Bytes(NewRel[f])
AtOne(t) == \E v \in Vers : \A f \in {R1, R2} : Bytes(t[f]) = Bytes(Rel(v)[f]) \/ t[f] \in OpContent

Note(d, o, n, t) ==
    /\ viol' = [viol EXCEPT !.relExact = @ \/ (o = "LIVE_OK" /\ ~ExactTree(t)),
                            !.oneRest = @ \/ (o \in {"LIVE_OK", "REFUSED", "ROLLED_BACK", "RECOVERED_OLD"} /\ ~AtOne(t)),
                            !.refusedWrote = @ \/ (o \in {"REFUSED", "BUSY"} /\ runW[d])]
    /\ wit' = [wit EXCEPT !.edit = @ \/ (o = "ROLLED_BACK" /\ casInfo[1] /= "none" /\ t[casInfo[1]] = casInfo[2]),
                          !.crashOld = @ \/ (o = "RECOVERED_OLD" /\ n > 0),
                          !.crashNew = @ \/ (o = "LIVE_OK" /\ rec[d]),
                          !.import = @ \/ (o = "LIVE_OK" /\ imp /\ t[H] = "nh"),
                          !.drift = @ \/ (o = "LIVE_OK" /\ t[C] = "d1"),
                          !.held = @ \/ (o = "LIVE_OK" /\ heldP /\ t[H] = "hx" /\ t[R1] = "n1")]

Finish(d, o) == /\ pc' = [pc EXCEPT ![d] = o] /\ Note(d, o, 0, live)

Release(d) == lock' = IF lock = d THEN 0 ELSE lock

\* ---------------------------------------------------------------- environment
Tick == /\ now < MaxT /\ now' = now + 1
        /\ UNCHANGED <<pc, tstart, lock, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp,
                       swapped, copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit, hb>>

EnvWrite(f, x) ==
    /\ live' = [live EXCEPT ![f] = x]
    /\ seen' = (seen \ {<<f, live[f]>>}) \cup {<<f, x>>}   \* the environment chose to discard its old content

OperatorEdit(f) ==
    /\ edits < MaxEdits /\ f \in {R1, R2, C, H} /\ live[f] \notin {"none", "e"}
    /\ EnvWrite(f, "e") /\ edits' = edits + 1
    /\ UNCHANGED <<now, pc, tstart, lock, inst, cur, manifest, hist, heldP, relC, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, desk, crashes, runW, rec, casInfo, viol, wit>>

HandRollback ==
    /\ edits < MaxEdits /\ live[R1] \in {"o1", "n1"}
    /\ EnvWrite(R1, "older_op") /\ edits' = edits + 1
    /\ UNCHANGED <<now, pc, tstart, lock, inst, cur, manifest, hist, heldP, relC, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, desk, crashes, runW, rec, casInfo, viol, wit>>

DeskWrite ==
    /\ desk = 0 /\ lock = 0 /\ live[C] /= "e"
    /\ EnvWrite(C, "d1") /\ desk' = 1
    /\ UNCHANGED <<now, pc, tstart, lock, inst, cur, manifest, hist, heldP, relC, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, edits, crashes, runW, rec, casInfo, viol, wit>>

\* Main moves on between deploys: the import pair puts h's LIVE bytes in history and drops the held entry.
ImportToMain ==
    /\ ~Busy /\ heldP /\ live[H] = "hx"
    /\ hist' = [hist EXCEPT ![H] = @ \cup {"hx"}] /\ imp' = TRUE /\ heldP' = FALSE
    /\ UNCHANGED <<now, pc, tstart, lock, live, inst, cur, manifest, relC, seen, kept, plan, exp, swapped, copy,
                   journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit>>

DropHeld ==
    /\ ~Busy /\ heldP /\ heldP' = FALSE
    /\ UNCHANGED <<now, pc, tstart, lock, live, inst, cur, manifest, hist, relC, seen, kept, imp, plan, exp,
                   swapped, copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit>>

Crash(d) ==
    /\ pc[d] \in Critical /\ crashes < MaxCrash
    /\ pc' = [pc EXCEPT ![d] = "dead"] /\ Release(d) /\ crashes' = crashes + 1
    /\ UNCHANGED <<now, tstart, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, edits, desk, runW, rec, casInfo, viol, wit>>

Env == Tick \/ HandRollback \/ DeskWrite \/ ImportToMain \/ DropHeld \/ (\E f \in Paths : OperatorEdit(f))

\* ---------------------------------------------------------------- the deployer
Start(d) ==
    /\ pc[d] = "idle" /\ GoOK(now)
    /\ pc' = [pc EXCEPT ![d] = "lock"] /\ tstart' = [tstart EXCEPT ![d] = now]
    /\ UNCHANGED <<now, lock, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit>>

Lock(d) ==
    /\ pc[d] = "lock"
    /\ IF Mutant = "no_pipeline_lock"
       THEN /\ pc' = [pc EXCEPT ![d] = "recover"] /\ UNCHANGED <<lock, viol, wit>>
       ELSE IF lock = 0
            THEN /\ lock' = d /\ pc' = [pc EXCEPT ![d] = "recover"] /\ UNCHANGED <<viol, wit>>
            ELSE /\ Finish(d, "BUSY") /\ UNCHANGED lock
    /\ UNCHANGED <<now, tstart, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo>>

\* Recovery reverts every swapped path by compare-and-swap (all at once in the model).
RevertOK == \A f \in swapped : Bytes(live[f]) = Bytes(NewRel[f])
Reverted == [f \in Paths |-> IF f \in swapped THEN copy[f] ELSE live[f]]
KeptAfterRevert == kept \ {<<f, copy[f]>> : f \in swapped}

RecoverOld(d) ==
    /\ live' = Reverted /\ kept' = KeptAfterRevert /\ swapped' = {} /\ cur' = "old" /\ journal' = "DONE"
    /\ pc' = [pc EXCEPT ![d] = "plan"] /\ Note(d, "RECOVERED_OLD", Cardinality(swapped), Reverted)
    /\ UNCHANGED <<rec, lock>>

Recover(d) ==
    /\ pc[d] = "recover"
    /\ IF journal \in {"STAGED", "SWAPPING", "ACTIVATED"} /\ Mutant /= "skip_recover"
       THEN IF journal /= "ACTIVATED" /\ cur = "old"
            THEN IF RevertOK THEN RecoverOld(d)
                 ELSE /\ Finish(d, "EMERGENCY") /\ Release(d) /\ UNCHANGED <<live, kept, swapped, journal, cur, rec>>
            ELSE IF (Mutating \ casKept) \subseteq swapped /\ cur = "new" /\ Verified("new")
                 THEN /\ pc' = [pc EXCEPT ![d] = "health"] /\ rec' = [rec EXCEPT ![d] = TRUE]
                      /\ UNCHANGED <<live, kept, swapped, journal, cur, lock, viol, wit>>
                 ELSE IF RevertOK THEN RecoverOld(d)
                      ELSE /\ Finish(d, "EMERGENCY") /\ Release(d)
                           /\ UNCHANGED <<live, kept, swapped, journal, cur, rec>>
       ELSE /\ pc' = [pc EXCEPT ![d] = "plan"] /\ UNCHANGED <<live, kept, swapped, journal, cur, rec, lock, viol, wit>>
    /\ UNCHANGED <<now, tstart, inst, manifest, hist, heldP, relC, seen, imp, plan, exp, copy, casKept, dw, edits,
                   desk, crashes, runW, casInfo>>

Plan(d) ==
    /\ pc[d] = "plan"
    /\ LET A == [f \in Paths |-> Act(f)]
           M == {f \in Paths : A[f] \in {"write", "remove", "create"}}
       IN IF \E f \in Paths : A[f] = "refuse"
          THEN /\ Finish(d, "REFUSED") /\ Release(d)
               /\ UNCHANGED <<plan, exp, swapped, journal, casKept, dw, casInfo>>
          ELSE IF M = {} /\ cur = "new"
               THEN /\ Finish(d, "LIVE_OK") /\ Release(d)
                    /\ UNCHANGED <<plan, exp, swapped, journal, casKept, dw, casInfo>>
               ELSE /\ plan' = A /\ exp' = live /\ swapped' = {} /\ journal' = "STAGED" /\ casKept' = {}
                    /\ dw' = {} /\ casInfo' = <<"none", "none">>
                    /\ pc' = [pc EXCEPT ![d] = "phase1"] /\ UNCHANGED <<lock, viol, wit>>
    /\ UNCHANGED <<now, tstart, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, copy, edits, desk,
                   crashes, runW, rec>>

Phase1(d) ==
    /\ pc[d] = "phase1"
    /\ journal' = "SWAPPING" /\ pc' = [pc EXCEPT ![d] = "swap"]
    /\ UNCHANGED <<now, tstart, lock, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp,
                   swapped, copy, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit>>

ForwardOK(d) == ~InWindow(now) /\ now - tstart[d] <= Budget
WinFlag == viol.win \/ now \in Blocked

\* Phase 2: one path at a time, compare-and-swap.
Swap(d, f) ==
    /\ pc[d] = "swap" /\ f \in Mutating \ (swapped \cup casKept)
    /\ IF ~ForwardOK(d)
       THEN /\ pc' = [pc EXCEPT ![d] = "rollback"]
            /\ UNCHANGED <<live, kept, swapped, copy, casKept, dw, seen, runW, casInfo, viol>>
       ELSE IF Mutant = "delete_on_remove" /\ plan[f] = "remove"
            THEN \* removal without keeping the bytes (and without a compare)
                 /\ live' = [live EXCEPT ![f] = "none"] /\ swapped' = swapped \cup {f}
                 /\ copy' = [copy EXCEPT ![f] = "none"] /\ dw' = dw \cup {f}
                 /\ runW' = [runW EXCEPT ![d] = TRUE]
                 /\ viol' = [viol EXCEPT !.win = WinFlag, !.cas = @ \/ live[f] /= exp[f]]
                 /\ UNCHANGED <<pc, kept, casKept, seen, casInfo>>
            ELSE IF live[f] = exp[f] \/ Mutant = "no_cas"
                 THEN LET out == IF Mutant = "no_cas" THEN exp[f] ELSE live[f]  \* no_cas keeps the planned bytes, not the actual
                      IN /\ live' = [live EXCEPT ![f] = NewRel[f]]
                         /\ copy' = [copy EXCEPT ![f] = out]
                         /\ kept' = IF out = "none" THEN kept ELSE kept \cup {<<f, out>>}
                         /\ swapped' = swapped \cup {f} /\ dw' = dw \cup {f}
                         /\ seen' = seen \cup {<<f, NewRel[f]>>}
                         /\ runW' = [runW EXCEPT ![d] = TRUE]
                         /\ viol' = [viol EXCEPT !.win = WinFlag, !.cas = @ \/ live[f] /= exp[f],
                                                 !.cfg = @ \/ (f = C /\ Bytes(live[f]) \notin hist[C])]
                         /\ UNCHANGED <<pc, casKept, casInfo>>
                 ELSE \* the swapped-out bytes are not the planned ones: reverse the exchange, keep the edit, roll back
                      /\ casKept' = casKept \cup {f} /\ casInfo' = <<f, live[f]>>
                      /\ pc' = [pc EXCEPT ![d] = "rollback"]
                      /\ UNCHANGED <<live, kept, swapped, copy, dw, seen, runW, viol>>
    /\ UNCHANGED <<now, tstart, lock, inst, cur, manifest, hist, heldP, relC, imp, plan, exp, journal, edits, desk,
                   crashes, rec, wit>>

LedgerAfter == [f \in Paths |-> IF plan[f] \in {"write", "create"} THEN NewRel[f]
                                ELSE IF plan[f] = "remove" THEN "none" ELSE live[f]]

Activate(d) ==
    /\ pc[d] = "swap" /\ casKept = {}
    /\ IF Mutant = "activate_early" THEN swapped /= Mutating \/ Mutating = {} ELSE Mutating \subseteq swapped
    /\ IF \A f \in Runtime : NewRel[f] = "none" \/ live[f] = NewRel[f]
       THEN \* the manifest is the release's (built from the staged tree); activate() verified LIVE against it
            /\ inst' = LedgerAfter
            /\ manifest' = [manifest EXCEPT !["new"] = [f \in Runtime |-> NewRel[f]]]
            /\ cur' = "new" /\ journal' = "ACTIVATED"
            /\ pc' = [pc EXCEPT ![d] = IF Mutating \subseteq swapped THEN "health" ELSE "swap"]
       ELSE \* LIVE no longer matches the release (an edit after its swap): activate() refuses -> rollback
            /\ pc' = [pc EXCEPT ![d] = "rollback"] /\ UNCHANGED <<inst, manifest, cur, journal>>
    /\ UNCHANGED <<now, tstart, lock, live, hist, heldP, relC, seen, kept, imp, plan, exp, swapped, copy, casKept,
                   dw, edits, desk, crashes, runW, rec, casInfo, viol, wit>>

Health(d) ==
    /\ pc[d] = "health" /\ journal = "ACTIVATED"
    /\ \E stuck \in BOOLEAN, tick \in BOOLEAN :                              \* the restart, then the probes
         LET run2 == IF stuck THEN hb.run ELSE "new"
             h2 == run2 = "new"                                              \* H2 (deploy): the new sha
         IN /\ \/ /\ Verified("new") /\ h2 /\ tick                          \* H4, H2, H3
                  /\ \A f \in RelPaths : (f = H /\ heldP) \/ live[f] = NewRel[f]    \* the shared success rule
                  /\ Finish(d, "LIVE_OK") /\ journal' = "DONE" /\ Release(d)
                  /\ hb' = [hb EXCEPT !.run = run2, !.okH2 = @ /\ h2 /\ tick]
               \/ /\ pc' = [pc EXCEPT ![d] = "rollback"] /\ UNCHANGED <<journal, lock, viol, wit>>
                  /\ hb' = [hb EXCEPT !.run = run2]
    /\ UNCHANGED <<now, tstart, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp, swapped,
                   copy, casKept, dw, edits, desk, crashes, runW, rec, casInfo>>

\* Rollback, in the order the code uses (TLC found the others unsafe for IdentityTruth): restore written
\* files by compare-and-swap, re-point current at the previous release, then restore removed files.
\* Restores wait a window out. Any path that is not the new bytes stops with EMERGENCY.
RevertStep(d, f) ==
    /\ \/ pc[d] = "rollback" /\ f \in swapped /\ plan[f] /= "remove"
       \/ pc[d] = "restore" /\ f \in swapped /\ plan[f] = "remove"
    /\ ~InWindow(now)
    /\ IF Bytes(live[f]) = Bytes(NewRel[f])
       THEN /\ live' = [live EXCEPT ![f] = copy[f]] /\ kept' = kept \ {<<f, copy[f]>>}
            /\ swapped' = swapped \ {f} /\ copy' = [copy EXCEPT ![f] = "none"]
            /\ viol' = [viol EXCEPT !.win = WinFlag]
            /\ UNCHANGED <<pc, lock, wit>>
       ELSE /\ Finish(d, "EMERGENCY") /\ Release(d) /\ UNCHANGED <<live, kept, swapped, copy>>
    /\ UNCHANGED <<now, tstart, inst, cur, manifest, hist, heldP, relC, seen, imp, plan, exp, journal, casKept, dw,
                   edits, desk, crashes, runW, rec, casInfo>>

Repoint(d) ==
    /\ pc[d] = "rollback" /\ \A f \in swapped : plan[f] = "remove"
    /\ cur' = "old" /\ pc' = [pc EXCEPT ![d] = "restore"]
    /\ UNCHANGED <<now, tstart, lock, live, inst, manifest, hist, heldP, relC, seen, kept, imp, plan, exp, swapped,
                   copy, journal, casKept, dw, edits, desk, crashes, runW, rec, casInfo, viol, wit>>

RollbackH2(got) == CASE Mutant = "rb_h2_expects_release" -> got = "old"     \* pre-M6.1-1: the previous sha
                     [] Mutant = "rb_h2_expects_new" -> got = "new"
                     [] Mutant = "rb_h2_unreachable_exact" -> got = "old" \/ got = hb.pbr
                     [] OTHER -> got = "old" \/ got = hb.pbr \/ (hb.pbr = "unreach" /\ got = "none")

Recheck(d) ==
    /\ pc[d] = "restore" /\ swapped = {}
    /\ \E tick \in BOOLEAN :                      \* restart onto the old release, then one re-check (no loop)
         \* The restore put back the bytes the bridge ran from at the baseline (H4 verified the previous
         \* identity before this step), so the restarted bridge reports what it reported then: hb.pbr.
         \* On a first deploy from A that is "none" (b0): A's bridge has no release field.
         LET run2 == IF hb.pbr = "unreach" THEN hb.b0 ELSE hb.pbr
             ok == tick /\ RollbackH2(run2)
         IN /\ IF ok THEN Finish(d, "ROLLED_BACK") ELSE Finish(d, "EMERGENCY")
            /\ hb' = [hb EXCEPT !.run = run2, !.fe = @ \/ (tick /\ ~ok)]
    /\ journal' = "DONE" /\ Release(d)
    /\ UNCHANGED <<now, tstart, live, inst, cur, manifest, hist, heldP, relC, seen, kept, imp, plan, exp, swapped,
                   copy, casKept, dw, edits, desk, crashes, runW, rec, casInfo>>

\* M6.1-1: the H2 baseline is journaled at the plan step, before the first LIVE write.
PlanH(d) == Plan(d) /\ \E down \in BOOLEAN :
                hb' = [hb EXCEPT !.pbr = IF pc'[d] /= "phase1" THEN @
                                         ELSE IF down /\ hb.run = hb.b0 THEN "unreach" ELSE hb.run]

Step(d) == ((Start(d) \/ Lock(d) \/ Recover(d) \/ Phase1(d) \/ Activate(d) \/ Repoint(d)
             \/ (\E f \in Paths : Swap(d, f) \/ RevertStep(d, f))) /\ UNCHANGED hb)
           \/ PlanH(d) \/ Health(d) \/ Recheck(d)

Next == (Env /\ UNCHANGED hb) \/ \E d \in D : Step(d) \/ (Crash(d) /\ UNCHANGED hb)

Spec == Init /\ [][Next]_vars /\ WF_vars(Tick) /\ \A d \in D : WF_vars(Step(d))

\* ---------------------------------------------------------------- invariants (§7.2)

\* Every content ever on LIVE (and not discarded by the environment itself) is on LIVE, in main's history,
\* or kept by the tool; operator/desk content only counts on LIVE or imported (see the header).
Safe(f, x) ==
    \/ live[f] = x
    \/ x = "none"
    \/ (x \notin OpContent /\ (Bytes(x) \in hist[f] \/ <<f, x>> \in kept))
    \/ (x \in OpContent /\ f = H /\ x = "hx" /\ imp)
NoSilentLoss == \A p \in seen : Safe(p[1], p[2])

\* At LIVE_OK every release path that is not held equals the release.
ReleaseExact == ~viol.relExact

\* No deploy action changes s; c changes only when its prior content is in history.
LiveOwnedKept == live[S] = "s0" /\ ~viol.cfg

\* A swap completes only if the swapped-out content equals the plan's expectation.
SwapIsCAS == ~viol.cas

\* No two deployers past the lock; none of them without it.
SingleWriter == /\ Cardinality({d \in D : pc[d] \in Critical}) <= 1
                /\ \A d \in D : pc[d] \in Critical => lock = d

\* After Recover or any terminal state the release-class tree is exactly one release (operator edits aside).
OneReleaseAtRest == ~viol.oneRest

\* current = S and the identity verifies => the runtime set is S.
IdentityTruth == Verified(cur) => \A f \in Runtime : Bytes(live[f]) = Bytes(Rel(cur)[f])

\* A held path with ruling PENDING is never written by the deploy.
HeldFrozen == heldP => H \notin dw

\* P3 (kept): no LIVE write in a blocked window; KILL never created; REFUSED/BUSY wrote nothing.
NoWriteInWindow == ~viol.win
KillNeverCreated == ~viol.kill
RefusedWroteNothing == ~viol.refusedWrote

\* Termination: every started run ends (or its process dies; the next start recovers it).
Termination == \A d \in D : (pc[d] \notin {"idle"}) ~> (pc[d] \in Terminal \cup {"dead"})

\* Health observed (M6.1-1/-2/-4): LIVE_OK only with H2 and H3 true; a rollback whose re-check tick
\* succeeded ends ROLLED_BACK, never a false EMERGENCY (A's bridge has no release field).
LiveOkObserved == hb.okH2
RollbackNotFalseEmergency == ~hb.fe

\* ---------------------------------------------------------------- witnesses (each must be reachable)
W_EditInPhase2Survives == ~wit.edit
W_CrashInPhase2RecoveredOld == ~wit.crashOld
W_CrashAfterActivationRecoveredNew == ~wit.crashNew
W_ImportThenDeploy == ~wit.import
W_ConfigDriftKept == ~wit.drift
W_HeldSurvivesDeploy == ~wit.held

THEOREM Spec => [](NoSilentLoss /\ ReleaseExact /\ LiveOwnedKept /\ SwapIsCAS /\ SingleWriter /\ OneReleaseAtRest
                   /\ IdentityTruth /\ HeldFrozen /\ NoWriteInWindow /\ KillNeverCreated /\ RefusedWroteNothing
                   /\ LiveOkObserved /\ RollbackNotFalseEmergency)
                /\ Termination
=============================================================================
