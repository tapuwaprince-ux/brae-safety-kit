----------------------------- MODULE DecisionLog -----------------------------
(***************************************************************************)
(* Decision log v2 (model, formal specification plan 6.5 and 6.8).            *)
(*                                                                         *)
(* The journal is append-only and hash-chained; the legacy file is its     *)
(* projection. Two writer processes append decisions, amend them and add   *)
(* reviews in any order, under one lock. The environment may crash at any  *)
(* write boundary (losing buffered bytes, tearing the row or the legacy    *)
(* line being written), and a capture step (the journal write) may fail.   *)
(* Every operation starts with Sync, which is the code's recovery          *)
(* (decision journal _v2_sync): a fast path that only compares      *)
(* lengths and the kind of the last row, and a full path that folds.       *)
(*                                                                         *)
(* Abstractions (README): a row's hash is a unique id `u`; `pv` is the id  *)
(* of the previous row. A legacy line is [d |-> decision id, v |->         *)
(* version, t |-> torn]. Legacy "size" is its line count, so an AMEND      *)
(* never changes it: the worst case for the fast path (a same-size         *)
(* rewrite). Replay is abstracted to "a non-adopted row with no GAP".      *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    NProcs,      \* writer processes
    MaxDec,      \* decisions appended in a behaviour
    MaxAmend,    \* amendments
    MaxReview,   \* reviews
    MaxCrash,    \* crashes
    MaxCapFail,  \* failed capture steps (journal write fails)
    MaxClock,    \* coarse clock ticks (only the id_from_clock mutant reads it)
    MUTANT       \* "none" or one of the six mutants of plan 6.8

Procs == 1..NProcs
NONE == 0
NoId == <<0, 0>>

Row(k, u, pv, d, i, v, a, ls) ==
    [k |-> k, u |-> u, pv |-> pv, d |-> d, i |-> i, v |-> v, a |-> a, ls |-> ls]
NoRow == Row("NONE", 0, 0, NoId, 0, 0, FALSE, <<>>)
TornRow == Row("TORN", 0, 0, NoId, 0, 0, FALSE, <<>>)
Line(d, v) == [d |-> d, v |-> v, t |-> FALSE]
TornLine == [d |-> NoId, v |-> 0, t |-> TRUE]

VARIABLES
    journal,    \* the journal file, row by row
    hist,       \* ghost: every row ever appended, in order
    legacy,     \* the legacy file, line by line
    lock,       \* NONE or the holder
    pc, op, buf,
    dirty,      \* the gap marker file (survives a crash)
    synced,     \* ghost: TRUE right after a Sync, until the next write
    nDec, nAm, nRev, nCrash, nCap,
    run, ctr, nextRun, nextUid, clock,
    returned,   \* ghost: decisions whose append returned to the caller
    capFailed,  \* ghost: [d, v] whose capture failed
    repaired    \* ghost: Sync has repaired a crash between journal and projection

vars == <<journal, hist, legacy, lock, pc, op, buf, dirty, synced, nDec, nAm, nRev,
          nCrash, nCap, run, ctr, nextRun, nextUid, clock, returned, capFailed, repaired>>

(* ---------------------------------------------------------------------- *)
(* Fold and chain                                                          *)
(* ---------------------------------------------------------------------- *)
StepF(ls, r) ==
    CASE r.k = "DECISION" -> Append(ls, Line(r.d, r.v))
      [] r.k = "AMEND" -> IF r.i \in 1..Len(ls)
                            THEN [ls EXCEPT ![r.i] = Line(ls[r.i].d, r.v)]
                            ELSE ls
      [] r.k = "IMPORT" -> r.ls
      [] OTHER -> ls

RECURSIVE FoldN(_, _)
FoldN(j, n) == IF n = 0 THEN <<>> ELSE StepF(FoldN(j, n - 1), j[n])
Fold(j) == FoldN(j, Len(j))

RECURSIVE LGU(_, _)
\* id of the last complete (non-torn) row among j[1..n]; 0 when there is none
LGU(j, n) == IF n = 0 THEN 0 ELSE IF j[n].k = "TORN" THEN LGU(j, n - 1) ELSE j[n].u

RECURSIVE ChainAll(_, _, _)
\* append row templates, each linked to the current tip and given a fresh id
ChainAll(j, rs, u) ==
    IF rs = <<>> THEN j
    ELSE ChainAll(Append(j, [Head(rs) EXCEPT !.u = u, !.pv = LGU(j, Len(j))]), Tail(rs), u + 1)

LastKind(j) == IF Len(j) = 0 THEN "NONE" ELSE j[Len(j)].k
DropTorn(l) == IF Len(l) > 0 /\ l[Len(l)].t THEN SubSeq(l, 1, Len(l) - 1) ELSE l

(* ---------------------------------------------------------------------- *)
(* Adoption rows (the gap is visible unless the gap_silent mutant)         *)
(* ---------------------------------------------------------------------- *)
GapRow(d) == Row("GAP", 0, 0, d, 0, 0, FALSE, <<>>)
Adopt1D(line) ==
    IF MUTANT = "gap_silent"
    THEN <<Row("DECISION", 0, 0, line.d, 0, line.v, FALSE, <<>>)>>
    ELSE <<GapRow(line.d), Row("DECISION", 0, 0, line.d, 0, line.v, TRUE, <<>>)>>
Adopt1A(i, line) ==
    IF MUTANT = "gap_silent"
    THEN <<Row("AMEND", 0, 0, line.d, i, line.v, FALSE, <<>>)>>
    ELSE <<GapRow(line.d), Row("AMEND", 0, 0, line.d, i, line.v, TRUE, <<>>)>>

RECURSIVE ExtraRows(_, _)
ExtraRows(L, n) == IF n > Len(L) THEN <<>> ELSE Adopt1D(L[n]) \o ExtraRows(L, n + 1)
RECURSIVE DiffRows(_, _, _)
DiffRows(F, L, n) ==
    IF n > Len(F) THEN <<>>
    ELSE (IF F[n] = L[n] THEN <<>> ELSE Adopt1A(n, L[n])) \o DiffRows(F, L, n + 1)
ReimportRows(L) == <<GapRow(NoId), Row("IMPORT", 0, 0, NoId, 0, 0, TRUE, L)>>

(* ---------------------------------------------------------------------- *)
(* Sync: the code's recovery, fast path then full path                     *)
(* ---------------------------------------------------------------------- *)
\* j1 is the journal after sealing a torn tail, so its last row is the code's `tip`
SyncMode(j1, F, L) ==
    LET full == dirty \/ LastKind(j1) = "AMEND"
        crashX == LastKind(j1) \in {"DECISION", "AMEND"} /\ L = FoldN(j1, Len(j1) - 1)
    IN  IF ~full /\ Len(L) = Len(F) THEN "keep"
        ELSE IF ~full /\ Len(L) > Len(F) THEN "extras"
        ELSE IF ~full /\ LastKind(j1) = "DECISION" /\ Len(L) + 1 = Len(F) THEN "project"
        ELSE IF L = F THEN "keep"
        ELSE IF crashX THEN "project"
        ELSE IF Len(L) >= Len(F) THEN "adopt"
        ELSE "reimport"

Sync(p) ==
    /\ pc[p] = "sync"
    /\ LET seal == IF LastKind(journal) = "TORN" THEN <<Row("SEAL", 0, 0, NoId, 0, 0, FALSE, <<>>)>> ELSE <<>>
           j1   == ChainAll(journal, seal, nextUid)
           u1   == nextUid + Len(seal)
           F    == Fold(j1)
           L    == DropTorn(legacy)
           mode == SyncMode(j1, F, L)
           rs   == CASE mode = "extras" -> ExtraRows(L, Len(F) + 1)
                     [] mode = "adopt" -> DiffRows(F, L, 1) \o ExtraRows(L, Len(F) + 1)
                     [] mode = "reimport" -> ReimportRows(L)
                     [] OTHER -> <<>>
           j2   == ChainAll(j1, rs, u1)
       IN /\ journal' = j2
          /\ hist' = hist \o SubSeq(j2, Len(journal) + 1, Len(j2))
          /\ nextUid' = u1 + Len(rs)
          /\ legacy' = IF mode = "project" THEN F ELSE L
          /\ repaired' = (repaired \/ mode = "project")
    /\ dirty' = FALSE
    /\ synced' = TRUE
    /\ pc' = [pc EXCEPT ![p] =
                CASE op[p] = "D" -> IF MUTANT = "projection_before_journal" THEN "lw1" ELSE "jw"
                  [] op[p] = "A" -> "ajw"
                  [] op[p] = "R" -> "jw"
                  [] OTHER -> "done"]
    /\ UNCHANGED <<lock, op, buf, nDec, nAm, nRev, nCrash, nCap, run, ctr, nextRun, clock,
                   returned, capFailed>>

(* ---------------------------------------------------------------------- *)
(* Operations                                                              *)
(* ---------------------------------------------------------------------- *)
Begin(p) ==
    /\ pc[p] = "idle" /\ lock = NONE
    /\ \E o \in {"D", "A", "R", "S"} :
         /\ (o = "D" => nDec < MaxDec)
         /\ (o = "A" => nAm < MaxAmend)
         /\ (o = "R" => nRev < MaxReview)
         /\ (o = "S" => ~synced)
         /\ op' = [op EXCEPT ![p] = o]
         /\ nDec' = IF o = "D" THEN nDec + 1 ELSE nDec
         /\ nAm' = IF o = "A" THEN nAm + 1 ELSE nAm
         /\ nRev' = IF o = "R" THEN nRev + 1 ELSE nRev
    /\ lock' = p
    /\ pc' = [pc EXCEPT ![p] = "sync"]
    /\ UNCHANGED <<journal, hist, legacy, buf, dirty, synced, nCrash, nCap, run, ctr, nextRun,
                   nextUid, clock, returned, capFailed, repaired>>

NewId(p) == IF MUTANT = "id_from_clock" THEN <<0, clock>> ELSE <<run[p], ctr[p] + 1>>

\* buffer the journal row; the decision id is drawn here (DECISION) or the review row built
JBuffer(p) ==
    /\ pc[p] = "jw"
    /\ LET row == IF op[p] = "D"
                  THEN Row("DECISION", nextUid, LGU(journal, Len(journal)), NewId(p), 0, 0, FALSE, <<>>)
                  ELSE Row("REVIEW", nextUid, LGU(journal, Len(journal)), NoId, 0, 0, FALSE, <<>>)
       IN buf' = [buf EXCEPT ![p] = row]
    /\ ctr' = IF op[p] = "D" THEN [ctr EXCEPT ![p] = ctr[p] + 1] ELSE ctr
    /\ nextUid' = nextUid + 1
    /\ pc' = [pc EXCEPT ![p] = "jf"]
    /\ lock' = IF MUTANT = "unlock_before_flush" THEN NONE ELSE lock
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, legacy, op, dirty, nDec, nAm, nRev, nCrash, nCap, run, nextRun,
                   clock, returned, capFailed, repaired>>

\* projection_before_journal: the legacy line before the journal row
LWriteFirst(p) ==
    /\ pc[p] = "lw1"
    /\ LET row == Row("DECISION", nextUid, LGU(journal, Len(journal)), NewId(p), 0, 0, FALSE, <<>>)
       IN /\ buf' = [buf EXCEPT ![p] = row]
          /\ legacy' = Append(legacy, Line(row.d, 0))
    /\ ctr' = [ctr EXCEPT ![p] = ctr[p] + 1]
    /\ nextUid' = nextUid + 1
    /\ pc' = [pc EXCEPT ![p] = "jf"]
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, lock, op, dirty, nDec, nAm, nRev, nCrash, nCap, run, nextRun,
                   clock, returned, capFailed, repaired>>

JFlush(p) ==
    /\ pc[p] = "jf"
    /\ journal' = Append(journal, buf[p])
    /\ hist' = Append(hist, buf[p])
    /\ pc' = [pc EXCEPT ![p] =
                IF op[p] = "D" /\ MUTANT # "projection_before_journal" THEN "lw" ELSE "done"]
    /\ synced' = FALSE
    /\ UNCHANGED <<legacy, lock, op, buf, dirty, nDec, nAm, nRev, nCrash, nCap, run, ctr, nextRun,
                   nextUid, clock, returned, capFailed, repaired>>

\* the capture step (journal write) fails: a gap marker, then the legacy write anyway
CapFail(p) ==
    /\ pc[p] = "jf" /\ op[p] = "D" /\ MUTANT # "projection_before_journal"
    /\ nCap < MaxCapFail
    /\ nCap' = nCap + 1
    /\ capFailed' = capFailed \cup {[d |-> buf[p].d, v |-> 0]}
    /\ dirty' = IF MUTANT = "gap_silent" THEN dirty ELSE TRUE
    /\ pc' = [pc EXCEPT ![p] = IF MUTANT = "capture_raises" THEN "raised" ELSE "lw"]
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, legacy, lock, op, buf, nDec, nAm, nRev, nCrash, run, ctr, nextRun,
                   nextUid, clock, returned, repaired>>

LWrite(p) ==
    /\ pc[p] = "lw"
    /\ legacy' = Append(legacy, Line(buf[p].d, 0))
    /\ pc' = [pc EXCEPT ![p] = "done"]
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, lock, op, buf, dirty, nDec, nAm, nRev, nCrash, nCap, run, ctr,
                   nextRun, nextUid, clock, returned, capFailed, repaired>>

\* AMEND: choose a line of the (synced) projection and a new version
AmendTarget(p, i) ==
    LET F == Fold(journal)
    IN Row("AMEND", nextUid, LGU(journal, Len(journal)), F[i].d, i, F[i].v + 1, FALSE, <<>>)

AmendBuffer(p) ==
    /\ pc[p] = "ajw"
    /\ IF Len(Fold(journal)) = 0
       THEN /\ pc' = [pc EXCEPT ![p] = "done"]
            /\ UNCHANGED <<journal, hist, legacy, buf, nextUid, synced>>
       ELSE \E i \in 1..Len(Fold(journal)) :
              LET row == AmendTarget(p, i)
              IN CASE MUTANT = "rewrite_in_place" ->
                        \* fact 1 restored: the decision's row is changed where it stands
                        LET hits == {k \in 1..Len(journal) : journal[k].k = "DECISION" /\ journal[k].d = row.d}
                            j2 == IF hits = {} THEN journal
                                  ELSE [journal EXCEPT ![CHOOSE k \in hits : TRUE].v = row.v]
                        IN /\ journal' = j2
                           /\ legacy' = Fold(j2)
                           /\ pc' = [pc EXCEPT ![p] = "done"]
                           /\ UNCHANGED <<hist, buf, nextUid>>
                           /\ synced' = FALSE
                   [] MUTANT = "projection_before_journal" ->
                        /\ legacy' = Fold(Append(journal, row))
                        /\ buf' = [buf EXCEPT ![p] = row]
                        /\ nextUid' = nextUid + 1
                        /\ pc' = [pc EXCEPT ![p] = "ajf"]
                        /\ synced' = FALSE
                        /\ UNCHANGED <<journal, hist>>
                   [] OTHER ->
                        /\ buf' = [buf EXCEPT ![p] = row]
                        /\ nextUid' = nextUid + 1
                        /\ pc' = [pc EXCEPT ![p] = "ajf"]
                        /\ synced' = FALSE
                        /\ UNCHANGED <<journal, hist, legacy>>
    /\ UNCHANGED <<lock, op, dirty, nDec, nAm, nRev, nCrash, nCap, run, ctr, nextRun, clock,
                   returned, capFailed, repaired>>

AmendFlush(p) ==
    /\ pc[p] = "ajf"
    /\ journal' = Append(journal, buf[p])
    /\ hist' = Append(hist, buf[p])
    /\ pc' = [pc EXCEPT ![p] = IF MUTANT = "projection_before_journal" THEN "done" ELSE "alw"]
    /\ synced' = FALSE
    /\ UNCHANGED <<legacy, lock, op, buf, dirty, nDec, nAm, nRev, nCrash, nCap, run, ctr, nextRun,
                   nextUid, clock, returned, capFailed, repaired>>

AmendCapFail(p) ==
    /\ pc[p] = "ajf" /\ MUTANT # "projection_before_journal"
    /\ nCap < MaxCapFail
    /\ nCap' = nCap + 1
    /\ capFailed' = capFailed \cup {[d |-> buf[p].d, v |-> buf[p].v]}
    /\ dirty' = IF MUTANT = "gap_silent" THEN dirty ELSE TRUE
    /\ pc' = [pc EXCEPT ![p] = IF MUTANT = "capture_raises" THEN "raised" ELSE "alwf"]
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, legacy, lock, op, buf, nDec, nAm, nRev, nCrash, run, ctr, nextRun,
                   nextUid, clock, returned, repaired>>

\* the projection: fold of the journal, temp name + rename (atomic)
AmendProject(p) ==
    /\ pc[p] = "alw"
    /\ legacy' = Fold(journal)
    /\ pc' = [pc EXCEPT ![p] = "done"]
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, lock, op, buf, dirty, nDec, nAm, nRev, nCrash, nCap, run, ctr,
                   nextRun, nextUid, clock, returned, capFailed, repaired>>

\* capture failed: the legacy line is rewritten anyway (gap mode), the marker is set
AmendProjectGap(p) ==
    /\ pc[p] = "alwf"
    /\ legacy' = IF buf[p].i \in 1..Len(legacy)
                 THEN [legacy EXCEPT ![buf[p].i] = Line(buf[p].d, buf[p].v)]
                 ELSE legacy
    /\ pc' = [pc EXCEPT ![p] = "done"]
    /\ synced' = FALSE
    /\ UNCHANGED <<journal, hist, lock, op, buf, dirty, nDec, nAm, nRev, nCrash, nCap, run, ctr,
                   nextRun, nextUid, clock, returned, capFailed, repaired>>

Release(p) ==
    /\ pc[p] \in {"done", "raised"}
    /\ lock' = IF lock = p THEN NONE ELSE lock
    /\ returned' = IF op[p] = "D" THEN returned \cup {buf[p].d} ELSE returned
    /\ pc' = [pc EXCEPT ![p] = "idle"]
    /\ op' = [op EXCEPT ![p] = "none"]
    /\ buf' = [buf EXCEPT ![p] = NoRow]
    /\ UNCHANGED <<journal, hist, legacy, dirty, synced, nDec, nAm, nRev, nCrash, nCap, run, ctr,
                   nextRun, nextUid, clock, capFailed, repaired>>

\* the host crashes: buffered bytes are lost, a row or a legacy line being written may be torn
Crash ==
    /\ nCrash < MaxCrash
    /\ \E tornJ, tornL \in BOOLEAN :
         /\ (tornJ => \E p \in Procs : pc[p] \in {"jf", "ajf"})
         /\ (tornL => \E p \in Procs : pc[p] \in {"lw", "lw1"})
         /\ journal' = IF tornJ THEN Append(journal, TornRow) ELSE journal
         /\ hist' = IF tornJ THEN Append(hist, TornRow) ELSE hist
         /\ legacy' = IF tornL THEN Append(legacy, TornLine) ELSE legacy
    /\ nCrash' = nCrash + 1
    /\ pc' = [p \in Procs |-> "idle"]
    /\ op' = [p \in Procs |-> "none"]
    /\ buf' = [p \in Procs |-> NoRow]
    /\ lock' = NONE
    /\ run' = [p \in Procs |-> nextRun + p]
    /\ ctr' = [p \in Procs |-> 0]
    /\ nextRun' = nextRun + NProcs
    /\ synced' = FALSE
    /\ UNCHANGED <<dirty, nDec, nAm, nRev, nCap, nextUid, clock, returned, capFailed, repaired>>

Tick ==
    /\ clock < MaxClock
    /\ clock' = clock + 1
    /\ UNCHANGED <<journal, hist, legacy, lock, pc, op, buf, dirty, synced, nDec, nAm, nRev,
                   nCrash, nCap, run, ctr, nextRun, nextUid, returned, capFailed, repaired>>

Init ==
    /\ journal = <<>> /\ hist = <<>> /\ legacy = <<>>
    /\ lock = NONE
    /\ pc = [p \in Procs |-> "idle"] /\ op = [p \in Procs |-> "none"] /\ buf = [p \in Procs |-> NoRow]
    /\ dirty = FALSE /\ synced = FALSE
    /\ nDec = 0 /\ nAm = 0 /\ nRev = 0 /\ nCrash = 0 /\ nCap = 0
    /\ run = [p \in Procs |-> p] /\ ctr = [p \in Procs |-> 0] /\ nextRun = NProcs
    /\ nextUid = 1 /\ clock = 0
    /\ returned = {} /\ capFailed = {} /\ repaired = FALSE

Next ==
    \/ \E p \in Procs :
         \/ Begin(p) \/ Sync(p) \/ JBuffer(p) \/ LWriteFirst(p) \/ JFlush(p) \/ CapFail(p)
         \/ LWrite(p) \/ AmendBuffer(p) \/ AmendFlush(p) \/ AmendCapFail(p) \/ AmendProject(p)
         \/ AmendProjectGap(p) \/ Release(p)
    \/ Crash
    \/ Tick

Spec == Init /\ [][Next]_vars

(* ---------------------------------------------------------------------- *)
(* Invariants (plan 6.8)                                                   *)
(* ---------------------------------------------------------------------- *)
\* No journal row is ever changed or removed
AppendOnly == journal = hist

\* Every row's prev is the id (hash) of the complete row before it
Chained == \A n \in 1..Len(journal) : journal[n].k # "TORN" => journal[n].pv = LGU(journal, n - 1)

\* After recovery the legacy file equals the fold of the journal
ProjectionIsFold == synced => legacy = Fold(journal)

\* An amended decision's first row is still in the journal
AmendKeepsOriginal ==
    \A n \in 1..Len(hist) :
        (hist[n].k = "DECISION" /\ ~hist[n].a) => \E m \in 1..Len(journal) : journal[m] = hist[n]

\* A failed capture step never prevents a decision row (or the sell behind it)
CaptureNeverBlocks ==
    \A d \in returned : \E n \in 1..Len(legacy) : legacy[n].d = d /\ ~legacy[n].t

HasGap(d) == \E n \in 1..Len(journal) : journal[n].k = "GAP" /\ journal[n].d = d
InJournal(c) == \E n \in 1..Len(journal) :
                    journal[n].k \in {"DECISION", "AMEND"} /\ journal[n].d = c.d /\ journal[n].v = c.v
Replayable(c) == (\E n \in 1..Len(journal) :
                    journal[n].k \in {"DECISION", "AMEND"} /\ journal[n].d = c.d
                    /\ journal[n].v = c.v /\ ~journal[n].a)
                 /\ ~HasGap(c.d)

\* A decision with a missing input has a GAP row, and replay of it is not MATCH
GapIsVisible == \A c \in capFailed : InJournal(c) => (HasGap(c.d) /\ ~Replayable(c))

\* No two decisions share a decision_id, including across runs that reuse a cycle id
IdUnique ==
    \A m, n \in 1..Len(journal) :
        (m < n /\ journal[m].k = "DECISION" /\ journal[n].k = "DECISION") => journal[m].d # journal[n].d

(* ---------------------------------------------------------------------- *)
(* Witnesses: each is violated, so the behaviour it names is reachable     *)
(* ---------------------------------------------------------------------- *)
W_crash_repaired == ~(repaired /\ synced)
W_gap_adopted == ~(\E n \in 1..Len(journal) : journal[n].k = "DECISION" /\ journal[n].a)
W_torn_sealed == ~(\E n \in 1..Len(journal) : journal[n].k = "SEAL")
W_amended == ~(synced /\ \E n \in 1..Len(journal) : journal[n].k = "AMEND" /\ ~journal[n].a)
=============================================================================
