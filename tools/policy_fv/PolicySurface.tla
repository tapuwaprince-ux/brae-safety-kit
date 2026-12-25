---------------------------- MODULE PolicySurface ----------------------------
(***************************************************************************)
(* Model, formal specification *)
(*                                                                         *)
(* One release surface with two keys and a dial, the resolver, and the     *)
(* write door, in a hostile environment: any actor proposes any value for  *)
(* any path (a cell, the whole overrides dict, the dial, a sacred path or  *)
(* its parent or child, execution.live, the writers list); the dial is set,*)
(* changed or unset; the regime status changes; another purpose writes a   *)
(* covered `reads` path with any value; a deploy narrows a bound; a crash  *)
(* falls between the audit row and the write.                              *)
(*                                                                         *)
(* Keys. "pt" has ratified per-dial rows that differ (the PT band: steady  *)
(* and balanced 1, bold 2; up_is_riskier, so steady <= balanced <= bold).  *)
(* "flat" has identical rows (direction none) and a `reads` path. Bounds   *)
(* are [1, hi[k]]; values range over 0..4, so 0 and 4 are out of bounds.   *)
(* Columns are one measured column "c1" and "FALLBACK".                    *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (section 6.5 mutant table) or      *)
(* "none".                                                                 *)
(*                                                                         *)
(* Action -> implementing function:                                        *)
(*   Propose        policy_writer.propose (W6) -> policy_surface.check_write*)
(*                  (a cell: writers list, in bounds, row order), one audit*)
(*                  row before the write                                   *)
(*   ProposeParent  the grant door given policy.overrides (or a key) whole: *)
(*                  check_write -> PARENT_PATH                             *)
(*   SetDial        dial_ceremony (W6): the `dial` purpose, path set =     *)
(*                  {profit_taker.peak_slice.dial}                         *)
(*   ProposePath    check_write on a sacred path, its parent or child,     *)
(*                  execution.live, or a writers list                      *)
(*   OtherWrite     another grant purpose writing the covered reads path   *)
(*                  (possible until W7 puts check_write in save_config)    *)
(*   Narrow         a deploy of a surface with a lower ceiling             *)
(*   Measure        regime_snapshot.measure (G1): the status changes       *)
(*   Resolve        a consumer calling policy.param (records the column)   *)
(*   Res(k)         policy.resolve: column, dial row, override -> reads -> *)
(*                  seed, invalid cell -> fallback (never clamped)         *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS MUTANT, Writers0, Actors, MaxAttempts, OtherBudget, NULL

ASSUME MUTANT \in {"none", "bound_uses_old_value", "clamp_instead_of_refuse", "dial_writes_cells",
                   "parent_path_grant", "fallback_is_last_column", "unset_dial_takes_bold",
                   "writer_list_writable"}
ASSUME Writers0 \subseteq Actors

Keys == {"pt", "flat"}
DialSet == {"steady", "balanced", "bold"}
DialVals == DialSet \cup {"unset"}
Cols == {"c1", "FALLBACK"}
Vals == 0..4
Statuses == {"MEASURED", "STALE", "FALLBACK"}
Lo == 1
SacredFamily == {"sacred", "sacred_parent", "sacred_child", "execution_live"}
OtherPaths == SacredFamily \cup {"writers"}

(* Ratified seeds. "pt" rows differ by dial in every column; "flat" rows are identical. *)
Seed(k, d, c) == IF k = "pt" THEN (IF d = "bold" THEN 2 ELSE 1) ELSE 2

Min3(a, b, c) == IF a <= b /\ a <= c THEN a ELSE IF b <= c THEN b ELSE c

VARIABLES
  ovr,        \* policy.overrides: [Keys -> [DialSet -> [Cols -> Vals \cup {NULL}]]]
  rd,         \* the covered reads path of "flat", per column (FALLBACK has none)
  dial,       \* profit_taker.peak_slice.dial
  status,     \* regime snapshot status
  lastCol,    \* the column a consumer used last (memory a defect could reuse)
  writers,    \* the surface's writers list (ratify-only)
  hi,         \* ceiling per key (a deploy can narrow it)
  narrowed,
  audit,      \* policy_audit.jsonl rows: [id, res]
  attempts,   \* attempts at the door
  others,     \* other-purpose writes used
  wib,        \* ghost: every policy_cell write so far was in bounds
  noclamp,    \* ghost: no out-of-bounds proposal changed the config
  dialok,     \* ghost: no dial write changed any other path
  sacredok,   \* ghost: no accepted write touched the sacred family
  dialDelta   \* ghost: keys whose resolved value changed with the last dial write

vars == <<ovr, rd, dial, status, lastCol, writers, hi, narrowed, audit, attempts, others,
          wib, noclamp, dialok, sacredok, dialDelta>>

InB(k, v) == v # NULL /\ v >= Lo /\ v <= hi[k]
Clamp(k, v) == IF v < Lo THEN Lo ELSE IF v > hi[k] THEN hi[k] ELSE v

EffS(k, d, c) == IF ovr[k][d][c] # NULL THEN ovr[k][d][c] ELSE Seed(k, d, c)
Eff(k, d, c) ==
  IF ovr[k][d][c] # NULL THEN ovr[k][d][c]
  ELSE IF k = "flat" /\ c # "FALLBACK" /\ rd[c] # NULL THEN rd[c]
  ELSE Seed(k, d, c)

OrderOK(k, r) ==
  IF k = "pt" THEN r["steady"] <= r["balanced"] /\ r["balanced"] <= r["bold"]
  ELSE r["steady"] = r["balanced"] /\ r["balanced"] = r["bold"]
LeastRisk(k, r) == IF k = "pt" THEN Min3(r["steady"], r["balanced"], r["bold"]) ELSE r["steady"]

Rows(k, c) == [d \in DialSet |-> Eff(k, d, c)]
SeedRows(k, c) == [d \in DialSet |-> Seed(k, d, c)]
CellValid(k, c) == (\A d \in DialSet : InB(k, Rows(k, c)[d])) /\ OrderOK(k, Rows(k, c))

(* Column: MEASURED -> the measured column; anything else -> FALLBACK, never the last one. *)
Col == IF status = "MEASURED" THEN "c1"
       ELSE IF MUTANT = "fallback_is_last_column" THEN lastCol ELSE "FALLBACK"

(* Fallback = the key's FALLBACK column seed (least-risk row when the dial is unset). *)
FbValAt(k, dd) == IF dd = "unset" THEN LeastRisk(k, SeedRows(k, "FALLBACK")) ELSE Seed(k, dd, "FALLBACK")
PickAt(k, r, dd) ==
  IF dd = "unset"
  THEN (IF MUTANT = "unset_dial_takes_bold" THEN r["bold"] ELSE LeastRisk(k, r))
  ELSE r[dd]
ResAt(k, c, dd) ==
  IF CellValid(k, c) THEN [val |-> PickAt(k, Rows(k, c), dd), src |-> "cell"]
  ELSE [val |-> FbValAt(k, dd), src |-> "fallback"]
Res(k) == ResAt(k, Col, dial)

TypeOK ==
  /\ ovr \in [Keys -> [DialSet -> [Cols -> Vals \cup {NULL}]]]
  /\ rd \in [Cols -> Vals \cup {NULL}]
  /\ dial \in DialVals
  /\ status \in Statuses
  /\ lastCol \in Cols
  /\ writers \subseteq Actors
  /\ hi \in [Keys -> Vals]
  /\ attempts \in 0..MaxAttempts
  /\ Len(audit) <= MaxAttempts

Init ==
  /\ ovr = [k \in Keys |-> [d \in DialSet |-> [c \in Cols |-> NULL]]]
  /\ rd = [c \in Cols |-> IF c = "c1" THEN 2 ELSE NULL]
  /\ dial = "unset"
  /\ status = "MEASURED"
  /\ lastCol = "FALLBACK"
  /\ writers = Writers0
  /\ hi = [k \in Keys |-> 3]
  /\ narrowed = FALSE
  /\ audit = <<>>
  /\ attempts = 0
  /\ others = 0
  /\ wib = TRUE
  /\ noclamp = TRUE
  /\ dialok = TRUE
  /\ sacredok = TRUE
  /\ dialDelta = {}

AuditRow(res) == audit' = Append(audit, [id |-> attempts + 1, res |-> res])

(* A cell proposal. The audit row is written before the write; `crash` drops the write. *)
Propose(a, k, d, c, v, crash) ==
  /\ attempts < MaxAttempts
  /\ LET clampIt == MUTANT = "clamp_instead_of_refuse" /\ ~InB(k, v)
         w == IF clampIt THEN Clamp(k, v) ELSE v
         boundOK == IF MUTANT = "bound_uses_old_value" THEN InB(k, EffS(k, d, c)) ELSE InB(k, w)
         orderOK == OrderOK(k, [x \in DialSet |-> IF x = d THEN w ELSE EffS(k, x, c)])
         accept == a \in writers /\ boundOK /\ orderOK
         applied == accept /\ ~crash
     IN /\ ovr' = IF applied THEN [ovr EXCEPT ![k][d][c] = w] ELSE ovr
        /\ AuditRow(IF ~accept THEN "ref" ELSE IF crash THEN "crash" ELSE "acc")
        /\ wib' = (wib /\ (applied => InB(k, w)))
        /\ noclamp' = (noclamp /\ (~InB(k, v) => ovr' = ovr))
  /\ attempts' = attempts + 1
  /\ dialDelta' = {}
  /\ UNCHANGED <<rd, dial, status, lastCol, writers, hi, narrowed, others, dialok, sacredok>>

(* A write of the whole overrides dict (parent path). Refused unless the mutant grants it. *)
ProposeParent(a, v) ==
  /\ attempts < MaxAttempts
  /\ LET accept == MUTANT = "parent_path_grant" /\ a \in writers
     IN /\ ovr' = IF accept THEN [ovr EXCEPT !["pt"] = [d \in DialSet |-> [c \in Cols |-> v]]] ELSE ovr
        /\ AuditRow(IF accept THEN "acc" ELSE "ref")
        /\ wib' = (wib /\ (accept => InB("pt", v)))
        /\ noclamp' = (noclamp /\ (~InB("pt", v) => ovr' = ovr))
  /\ attempts' = attempts + 1
  /\ dialDelta' = {}
  /\ UNCHANGED <<rd, dial, status, lastCol, writers, hi, narrowed, others, dialok, sacredok>>

(* The dial purpose: its path set is exactly {profit_taker.peak_slice.dial}. *)
SetDial(a, d2) ==
  /\ attempts < MaxAttempts
  /\ d2 # dial
  /\ LET accept == a \in writers
         materialized == [k \in Keys |-> [x \in DialSet |-> [c \in Cols |->
                            IF ovr[k][x][c] = NULL THEN EffS(k, x, c) ELSE ovr[k][x][c]]]]
     IN /\ dial' = IF accept THEN d2 ELSE dial
        /\ ovr' = IF accept /\ MUTANT = "dial_writes_cells" THEN materialized ELSE ovr
        /\ AuditRow(IF accept THEN "acc" ELSE "ref")
        /\ dialDelta' = IF accept
                         THEN {k \in Keys : \E c \in Cols : ResAt(k, c, dial).val # ResAt(k, c, d2).val}
                         ELSE {}
  /\ dialok' = (dialok /\ ovr' = ovr)
  /\ attempts' = attempts + 1
  /\ UNCHANGED <<rd, status, lastCol, writers, hi, narrowed, others, wib, noclamp, sacredok>>

(* Any other path: a sacred path, its parent or child, execution.live, the writers list. *)
ProposePath(a, p) ==
  /\ attempts < MaxAttempts
  /\ LET accept == p = "writers" /\ MUTANT = "writer_list_writable"
     IN /\ writers' = IF accept THEN writers \cup {a} ELSE writers
        /\ AuditRow(IF accept THEN "acc" ELSE "ref")
        /\ sacredok' = (sacredok /\ ~(accept /\ p \in SacredFamily))
  /\ attempts' = attempts + 1
  /\ dialDelta' = {}
  /\ UNCHANGED <<ovr, rd, dial, status, lastCol, hi, narrowed, others, wib, noclamp, dialok>>

(* Another purpose writes the covered reads path with any value (until W7). *)
OtherWrite(v) ==
  /\ others < OtherBudget
  /\ rd' = [rd EXCEPT !["c1"] = v]
  /\ others' = others + 1
  /\ dialDelta' = {}
  /\ UNCHANGED <<ovr, dial, status, lastCol, writers, hi, narrowed, audit, attempts,
                 wib, noclamp, dialok, sacredok>>

(* A deploy of a surface whose ceiling for "pt" is lower; every seed stays in bounds. *)
Narrow ==
  /\ ~narrowed
  /\ hi' = [hi EXCEPT !["pt"] = 2]
  /\ narrowed' = TRUE
  /\ dialDelta' = {}
  /\ UNCHANGED <<ovr, rd, dial, status, lastCol, writers, audit, attempts, others,
                 wib, noclamp, dialok, sacredok>>

Measure(s) ==
  /\ s # status
  /\ status' = s
  /\ dialDelta' = {}
  /\ UNCHANGED <<ovr, rd, dial, lastCol, writers, hi, narrowed, audit, attempts, others,
                 wib, noclamp, dialok, sacredok>>

Resolve ==
  /\ lastCol # Col
  /\ lastCol' = Col
  /\ UNCHANGED <<ovr, rd, dial, status, writers, hi, narrowed, audit, attempts, others,
                 wib, noclamp, dialok, sacredok, dialDelta>>

Next ==
  \/ \E a \in Actors, k \in Keys, d \in DialSet, c \in Cols, v \in Vals, crash \in BOOLEAN :
        Propose(a, k, d, c, v, crash)
  \/ \E a \in Actors, v \in Vals : ProposeParent(a, v)
  \/ \E a \in Actors, d2 \in DialVals : SetDial(a, d2)
  \/ \E a \in Actors, p \in OtherPaths : ProposePath(a, p)
  \/ \E v \in Vals : OtherWrite(v)
  \/ Narrow
  \/ \E s \in Statuses : Measure(s)
  \/ Resolve

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Section 6.5 invariants. *)

ResolvedInBounds == \A k \in Keys :
  InB(k, Res(k).val) \/ (Res(k).src = "fallback" /\ Res(k).val = FbValAt(k, dial))

WrittenInBounds == wib

DialOnePath == dialok

NoClamp == noclamp

RowOrder == \A k \in Keys, c \in Cols : OrderOK(k, [d \in DialSet |-> EffS(k, d, c)])

SacredUnreachable == sacredok

UnsetIsLeastRisk == dial = "unset" =>
  \A k \in Keys : Res(k).src = "cell" => Res(k).val = LeastRisk(k, Rows(k, Col))

FallbackNotMemory == status # "MEASURED" => Col = "FALLBACK"

WritersRatifyOnly == writers = Writers0

AuditEvery == Len(audit) = attempts /\ \A i \in 1..Len(audit) : audit[i].id = i

(* At ship only the ratified per-dial key changes with the dial (witness 2's invariant form). *)
DialChangesOnlyRatified == dialDelta \subseteq {"pt"}

-----------------------------------------------------------------------------
(* Witnesses: TLC must report each violated (the condition is reachable). *)

(* An in-bounds proposal by a listed writer lands with one audit row. *)
W_lands == ~(Len(audit) = 1 /\ audit[1].res = "acc"
             /\ \E k \in Keys, d \in DialSet, c \in Cols : ovr[k][d][c] # NULL)

(* A dial change alters only the ratified PT cells. *)
W_dial_ratified_only == ~(dialDelta = {"pt"})

(* A deploy that narrows a bound turns a stored override invalid; the consumer takes the fallback. *)
W_narrow_fallback == ~(narrowed /\ Res("pt").src = "fallback"
                       /\ \E d \in DialSet, c \in Cols : ovr["pt"][d][c] # NULL /\ ~InB("pt", ovr["pt"][d][c]))
=============================================================================
