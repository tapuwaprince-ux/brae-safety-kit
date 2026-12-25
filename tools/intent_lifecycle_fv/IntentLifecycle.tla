--------------------------- MODULE IntentLifecycle ---------------------------
(***************************************************************************)
(* Model intent lifecycle, formal specification, *)
(* with the phase II additions of formal specification    *)
(*                                                                         *)
(* One wallet on one chain (CHAIN = "base" or "solana"), engine processes  *)
(* that arm / sign / send, a resolver that only reads the chain and writes *)
(* journal rows, two operators, and a hostile environment: crashes, torn   *)
(* appends, lost tails (also while a transaction is still pending), the    *)
(* network accepting a send whatever the client was told, inclusion and    *)
(* reorg above finalized, stale operator views, a lying operator, foreign  *)
(* transactions at our nonce, two copies of the cycle module in one        *)
(* process (OneDecision), and a live run whose executor import failed      *)
(* (LiveNoExec).                                                           *)
(*                                                                         *)
(* Heights are relational (included / finalized / seen-by-operator /       *)
(* past-last-valid-height flags) rather than counters, so behaviours are   *)
(* finite without a height bound and liveness can be checked.              *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (mutant tables) or "none".         *)
(*                                                                         *)
(* Action -> implementing function (refinement table):                     *)
(*   WriteIntent        write_ahead_intent_journal.write_intent; the mem   *)
(*                      guard is the cycle module's own run record, one    *)
(*                      object with the phase II module alias (suite)    *)
(*   Arm / ArmRefused   intent_lifecycle.arm (fold + checks under the      *)
(*                      journal lock: INV-1, INV-4, INV-6, WATCH_OPEN,     *)
(*                      PREV_NONCE_UNFINALIZED_NOT_OURS)                   *)
(*   SignSendB          Base executor: signer call (signs and sends)       *)
(*   SignS              Solana executor: signer call (signs only, A-4)     *)
(*   WriteSigned        intent_lifecycle.signed                            *)
(*   SendS              Solana executor: sendTransaction (same bytes)      *)
(*   RefuseLive         cycle: live mode, executor not imported: refuse    *)
(*                      and mark ABORTED LIVE_OFFLINE (suite)        *)
(*   AccountB/AccountS  intent_lifecycle.account_and_record                *)
(*   WatchOpen          intent_lifecycle.watch_open_reading + open_watch   *)
(*   WatchRelease       intent_lifecycle.watch_release_reading +           *)
(*                      release_watch (the fold checks value > bound)      *)
(*   LegWatchOpen/-Rel. the same, for a Solana leg armed and not signed    *)
(*   AdoptS             intent_lifecycle.solana_message_sha + adopt_signed *)
(*   ResolveB           chain_readback.BaseAdapter.resolve + lc.verdict    *)
(*   ResolveS           chain_readback.SolanaAdapter.resolve + lc.verdict  *)
(*   NeverSent          intent_resolver._resolve_leg (Solana, unsigned)    *)
(*   Mark               intent_lifecycle.mark (decide, section 5.3)        *)
(*   Book / FillApplied model item 14 (suite); lc.fill_applied. A     *)
(*                      crash between the two is the gap between these two *)
(*                      separate resolver steps                            *)
(*   TornWrite / Seal   durable_jsonl torn tail and TORN_TAIL_SEAL         *)
(*   LoseTail           power loss dropping the last flushed row (C13)     *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Intents, Procs, Ops, Legs, Nonces, CHAIN, MUTANT,
          CrashBudget, TornBudget, LoseBudget, ForeignBudget, ReorgBudget, LieBudget,
          NoOp, OneDecision, LiveNoExec

ASSUME CHAIN \in {"base", "solana"}
ASSUME Cardinality(Ops) = 2
ASSUME OneDecision \in BOOLEAN /\ LiveNoExec \in BOOLEAN

Attempts == Intents \X Legs
NoneA == <<"none", "none">>
ForeignA == <<"foreign", "foreign">>
Verdicts == {"none", "CONFIRMED", "FAILED", "DROPPED", "CONSUMED", "NEVER_SENT"}

(* OneDecision: both intents are the same trade decision of one run (the second module copy
   re-entering it). ModOf: the module object a process runs in; one object with the alias. *)
Dec(i) == IF OneDecision THEN "d" ELSE i
Mods == Procs \cup {"m"}
ModOf(p) == IF MUTANT = "second_module_copy" THEN p ELSE "m"

VARIABLES
  (* durable journal, folded *)
  written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held,
  (* durable journal: the watch rows (4.6) and LIVE_OFFLINE marks *)
  wOpen, wRel, wB, wCov, lwOpen, lwRel, liveRefused,
  (* durable book (a different file), and paper fills *)
  jBook, bookIds, paper,
  (* appender *)
  torn, tornIntent, last,
  (* engine processes (memory: lost on crash) *)
  pc, cur, mem,
  (* network and chain *)
  handed, accepted, timeoutSeen,
  incl, inclOk, inclFin, opSees,
  sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS,
  (* environment *)
  liar, budget, nullSeen,
  (* ghosts for the invariants and witnesses *)
  crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted, lostArmed, inclCount, lateLand

xvars == <<wOpen, wRel, wB, wCov, lwOpen, lwRel, liveRefused>>
jvars == <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held, xvars>>
bvars == <<jBook, bookIds, paper>>
wvars == <<torn, tornIntent, last>>
pvars == <<pc, cur, mem>>
nvars == <<handed, accepted, timeoutSeen, incl, inclOk, inclFin, opSees,
           sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS>>
evars == <<liar, budget, nullSeen>>
gvars == <<crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted, lostArmed, inclCount, lateLand>>
vars == <<jvars, bvars, wvars, pvars, nvars, evars, gvars>>

-----------------------------------------------------------------------------
(* Chain views *)

LC == Cardinality({n \in Nonces : incl[n] # NoneA})            \* Base count at latest
BothSee(n) == \A o \in Ops : opSees[o][n]
FCB == Cardinality({n \in Nonces : BothSee(n)})                 \* finalized count both operators show
AgreedFC == \E c \in 0..Cardinality(Nonces) :                   \* both report one finalized count
              \A o \in Ops : Cardinality({n \in Nonces : opSees[o][n]}) = c

InclAt(a) == {n \in Nonces : incl[n] = a}
Included(a) == IF CHAIN = "base" THEN InclAt(a) # {} ELSE sIncl[a]
IncludedOk(a) == IF CHAIN = "base" THEN \E n \in InclAt(a) : inclOk[n] ELSE sIncl[a] /\ sOk[a]
IncludedOkFin(a) == IF CHAIN = "base" THEN \E n \in InclAt(a) : inclOk[n] /\ inclFin[n]
                    ELSE sIncl[a] /\ sOk[a] /\ sFin[a]
(* the network may still include it *)
CanStill(a) == accepted[a] /\ ~Included(a) /\
               IF CHAIN = "base" THEN aNonce[a] \in Nonces /\ incl[aNonce[a]] = NoneA
               ELSE ~tipPast[a]

Busy(i) == \E p \in Procs : pc[p] # "idle" /\ cur[p][1] = i
Orphan(n) == incl[n] = ForeignA \/ (incl[n] \in Attempts /\ ~jArmed[incl[n]])
OrphanS(a) == ~jSigned[a]
MaxOf(S) == CHOOSE x \in S : \A y \in S : y <= x

(* every durable write: seal a torn tail first, remember the row for LoseTail *)
DW(kind, i, a) == /\ torn' = FALSE
                  /\ tornIntent' = tornIntent
                  /\ last' = <<kind, i, a>>
                  /\ sealedAfterTorn' = (sealedAfterTorn \/ torn)
                  /\ UNCHANGED <<crashMid, gapArm, armUnacct, orphanAdopted, lostArmed, inclCount, lateLand>>

-----------------------------------------------------------------------------
Init ==
  /\ written = {} /\ jIntent = [i \in Intents |-> FALSE]
  /\ jArmed = [a \in Attempts |-> FALSE] /\ aNonce = [a \in Attempts |-> -1]
  /\ jSigned = [a \in Attempts |-> FALSE] /\ jVerdict = [a \in Attempts |-> "none"]
  /\ jTerm = [i \in Intents |-> "open"] /\ jFill = [i \in Intents |-> FALSE]
  /\ acctB = {} /\ acctS = {} /\ held = {}
  /\ wOpen = [i \in Intents |-> FALSE] /\ wRel = [i \in Intents |-> FALSE]
  /\ wB = [i \in Intents |-> -1] /\ wCov = [i \in Intents |-> {}]
  /\ lwOpen = [a \in Attempts |-> FALSE] /\ lwRel = [a \in Attempts |-> FALSE]
  /\ liveRefused = {}
  /\ jBook = [i \in Intents |-> 0] /\ bookIds = {} /\ paper = {}
  /\ torn = FALSE /\ tornIntent = "none" /\ last = <<"none", "none", NoneA>>
  /\ pc = [p \in Procs |-> "idle"] /\ cur = [p \in Procs |-> NoneA] /\ mem = [m \in Mods |-> {}]
  /\ handed = [a \in Attempts |-> 0] /\ accepted = [a \in Attempts |-> FALSE]
  /\ timeoutSeen = [a \in Attempts |-> FALSE]
  /\ incl = [n \in Nonces |-> NoneA] /\ inclOk = [n \in Nonces |-> FALSE]
  /\ inclFin = [n \in Nonces |-> FALSE] /\ opSees = [o \in Ops |-> [n \in Nonces |-> FALSE]]
  /\ sIncl = [a \in Attempts |-> FALSE] /\ sOk = [a \in Attempts |-> FALSE]
  /\ sFin = [a \in Attempts |-> FALSE] /\ tipPast = [a \in Attempts |-> FALSE]
  /\ expired = [a \in Attempts |-> FALSE]
  /\ opSeesS = [o \in Ops |-> [a \in Attempts |-> FALSE]]
  /\ opExpS = [o \in Ops |-> [a \in Attempts |-> FALSE]]
  /\ liar = NoOp
  /\ budget = [crash |-> CrashBudget, torn |-> TornBudget, lose |-> LoseBudget,
               foreign |-> ForeignBudget, reorg |-> ReorgBudget, lie |-> LieBudget]
  /\ nullSeen = [o \in Ops |-> [a \in Attempts |-> FALSE]]
  /\ crashMid = {} /\ gapArm = FALSE /\ armUnacct = FALSE /\ sealedAfterTorn = FALSE
  /\ orphanAdopted = FALSE /\ lostArmed = {} /\ inclCount = [a \in Attempts |-> 0]
  /\ lateLand = {}

-----------------------------------------------------------------------------
(* Engine processes *)

WriteIntent(p, i) ==            \* the cycle writes the intent row (C0 -> C2)
  /\ pc[p] = "idle" /\ i \notin written
  /\ OneDecision => /\ Dec(i) \notin mem[ModOf(p)]    \* this run already executed the decision
                    /\ ~\E j \in Intents : Dec(j) = Dec(i) /\ jIntent[j] /\ jTerm[j] = "open"   \* in-flight: same trade busy
  /\ written' = written \cup {i}
  /\ jIntent' = [jIntent EXCEPT ![i] = TRUE]
  /\ pc' = [pc EXCEPT ![p] = "hasI"] /\ cur' = [cur EXCEPT ![p] = <<i, "none">>]
  /\ mem' = IF OneDecision THEN [mem EXCEPT ![ModOf(p)] = @ \cup {Dec(i)}] ELSE mem   \* else Dec(i) = i: `written` is the record
  /\ DW("intent", i, NoneA)
  /\ UNCHANGED <<jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held, xvars,
                 bvars, nvars, evars>>

Join(p, i) ==                   \* a second process or module copy joins an intent in flight
  /\ pc[p] = "idle" /\ jIntent[i] /\ jTerm[i] = "open" /\ Busy(i)
  /\ pc' = [pc EXCEPT ![p] = "hasI"] /\ cur' = [cur EXCEPT ![p] = <<i, "none">>]
  /\ UNCHANGED <<jvars, bvars, wvars, mem, nvars, evars, gvars>>

LegOk(i, l) == l = "swap" \/ ~jArmed[<<i, "swap">>]      \* approvals precede the swap

AccountedNow == IF CHAIN = "base" THEN \A n \in Nonces : BothSee(n) => n \in acctB
                ELSE \A a \in Attempts : (\A o \in Ops : opSeesS[o][a]) => a \in acctS

PendingOthers(i) == Cardinality({a \in Attempts : a[1] # i /\ jArmed[a] /\ jVerdict[a] = "none" /\ ~Included(a)})
ArmNonce(i) == IF MUTANT = "pending_nonce" THEN LC + PendingOthers(i) ELSE LC

(* Base, phase II: the previous nonce is finalized, or it is one of our journaled attempts. With
   the watch bound below this keeps a lost ARMED row's nonce at or under the bound even when a
   reorg above finalized lowers the latest count between the arm and the watch. *)
PrevOk(n) == n = FCB \/ \E b \in Attempts : jArmed[b] /\ aNonce[b] = n - 1

ArmChecks(i, l) ==
  /\ ~LiveNoExec                                    \* no live executor: nothing is armed
  /\ jIntent[i] /\ jTerm[i] = "open" /\ ~jArmed[<<i, l>>]
  /\ ~wOpen[i]                                      \* WATCH_OPEN: the resolver is closing it
  /\ (MUTANT = "no_accounting" \/ AccountedNow)
  /\ (CHAIN = "solana" \/ (ArmNonce(i) \in Nonces /\ PrevOk(ArmNonce(i))))

ArmEffects(p, i, l) ==
  /\ jArmed' = [jArmed EXCEPT ![<<i, l>>] = TRUE]
  /\ aNonce' = IF CHAIN = "base" THEN [aNonce EXCEPT ![<<i, l>>] = ArmNonce(i)] ELSE aNonce
  /\ pc' = [pc EXCEPT ![p] = "armed"] /\ cur' = [cur EXCEPT ![p] = <<i, l>>]
  /\ torn' = FALSE /\ tornIntent' = tornIntent /\ last' = <<"armed", i, <<i, l>>>>
  /\ sealedAfterTorn' = (sealedAfterTorn \/ torn)
  /\ gapArm' = (gapArm \/ (CHAIN = "base" /\ ArmNonce(i) > LC))
  /\ armUnacct' = (armUnacct \/ ~AccountedNow)
  /\ UNCHANGED <<crashMid, orphanAdopted, lostArmed, inclCount, lateLand>>
  /\ UNCHANGED <<written, jIntent, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held, xvars,
                 mem, bvars, nvars, evars>>

Arm(p, l) ==                    \* fold + checks + append, atomically under the journal lock
  /\ MUTANT # "no_lock" /\ MUTANT # "sign_before_arm"
  /\ pc[p] = "hasI" /\ cur[p][2] = "none" /\ LegOk(cur[p][1], l)
  /\ ArmChecks(cur[p][1], l)
  /\ ArmEffects(p, cur[p][1], l)

ArmRefused(p) ==
  /\ pc[p] = "hasI"
  /\ \A l \in Legs : ~(LegOk(cur[p][1], l) /\ ArmChecks(cur[p][1], l))
  /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]
  /\ UNCHANGED <<jvars, bvars, wvars, mem, nvars, evars, gvars>>

(* mutant _no_lock: the fold and the append are separate steps *)
ArmCheckNoLock(p, l) ==
  /\ MUTANT = "no_lock" /\ pc[p] = "hasI" /\ cur[p][2] = "none" /\ LegOk(cur[p][1], l)
  /\ ArmChecks(cur[p][1], l)
  /\ pc' = [pc EXCEPT ![p] = "checked"] /\ cur' = [cur EXCEPT ![p] = <<cur[p][1], l>>]
  /\ UNCHANGED <<jvars, bvars, wvars, mem, nvars, evars, gvars>>
ArmWriteNoLock(p) ==
  /\ MUTANT = "no_lock" /\ pc[p] = "checked"
  /\ ArmEffects(p, cur[p][1], cur[p][2])

(* Live mode with the executor import failed (fact 7). Correct: refuse, mark ABORTED
   LIVE_OFFLINE. Mutant _paper_on_live_offline: the paper branch fills and reports ok. *)
RefuseLive(p) ==
  /\ LiveNoExec /\ MUTANT # "paper_on_live_offline"
  /\ pc[p] = "hasI" /\ cur[p][2] = "none"
  /\ jTerm[cur[p][1]] = "open" /\ \A l \in Legs : ~jArmed[<<cur[p][1], l>>]
  /\ jTerm' = [jTerm EXCEPT ![cur[p][1]] = "ABORTED"]
  /\ liveRefused' = liveRefused \cup {cur[p][1]}
  /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]
  /\ DW("mark", cur[p][1], NoneA)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jFill, acctB, acctS, held,
                 wOpen, wRel, wB, wCov, lwOpen, lwRel, mem, bvars, nvars, evars>>
PaperFill(p) ==
  /\ LiveNoExec /\ MUTANT = "paper_on_live_offline"
  /\ pc[p] = "hasI" /\ cur[p][2] = "none" /\ jTerm[cur[p][1]] = "open"
  /\ paper' = paper \cup {cur[p][1]}
  /\ jTerm' = [jTerm EXCEPT ![cur[p][1]] = "COMMITTED"]
  /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]
  /\ DW("mark", cur[p][1], NoneA)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jFill, acctB, acctS, held, xvars,
                 jBook, bookIds, mem, nvars, evars>>

(* Base: one signer call signs and sends. The network may take it whatever the client hears. *)
SignSendB(p) ==
  /\ CHAIN = "base" /\ pc[p] = "armed"
  /\ LET a == cur[p] IN
     \E acc \in BOOLEAN, r \in {"timeout", "other"} :    \* hash and error say the same: nothing
       /\ handed' = [handed EXCEPT ![a] = @ + 1]
       /\ accepted' = [accepted EXCEPT ![a] = @ \/ acc]
       /\ timeoutSeen' = [timeoutSeen EXCEPT ![a] = @ \/ (r = "timeout" /\ acc)]
       /\ pc' = [pc EXCEPT ![p] = "sent"]
       /\ IF MUTANT = "abort_on_timeout" /\ r = "timeout"
            THEN /\ jTerm' = [jTerm EXCEPT ![a[1]] = "ABORTED"]
                 /\ DW("mark", a[1], NoneA)
            ELSE UNCHANGED <<jTerm, wvars, gvars>>
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jFill, acctB, acctS, held, xvars,
                 bvars, cur, mem, incl, inclOk, inclFin, opSees, sIncl, sOk, sFin, tipPast, expired,
                 opSeesS, opExpS, evars>>

(* mutant _sign_before_arm: the signer is called, then the ARMED row is appended *)
SignEarly(p, l) ==
  /\ MUTANT = "sign_before_arm" /\ CHAIN = "base"
  /\ pc[p] = "hasI" /\ cur[p][2] = "none" /\ LegOk(cur[p][1], l) /\ ArmChecks(cur[p][1], l)
  /\ LET a == <<cur[p][1], l>> IN
     \E acc \in BOOLEAN :
       /\ handed' = [handed EXCEPT ![a] = @ + 1]
       /\ accepted' = [accepted EXCEPT ![a] = @ \/ acc]
       /\ aNonce' = [aNonce EXCEPT ![a] = LC]
       /\ pc' = [pc EXCEPT ![p] = "early"] /\ cur' = [cur EXCEPT ![p] = a]
  /\ UNCHANGED <<written, jIntent, jArmed, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held, xvars,
                 bvars, wvars, mem, timeoutSeen, incl, inclOk, inclFin, opSees, sIncl, sOk, sFin,
                 tipPast, expired, opSeesS, opExpS, evars, gvars>>
ArmLate(p) ==
  /\ MUTANT = "sign_before_arm" /\ pc[p] = "early"
  /\ jArmed' = [jArmed EXCEPT ![cur[p]] = TRUE]
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ DW("armed", cur[p][1], cur[p])
  /\ UNCHANGED <<written, jIntent, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held, xvars,
                 bvars, cur, mem, nvars, evars>>

(* Solana: the signer only signs (A-4); SIGNED is durable before the first send *)
SignS(p) ==
  /\ CHAIN = "solana" /\ pc[p] = "armed"
  /\ handed' = [handed EXCEPT ![cur[p]] = @ + 1]
  /\ pc' = [pc EXCEPT ![p] = "sigmem"]
  /\ UNCHANGED <<jvars, bvars, wvars, cur, mem, accepted, timeoutSeen, incl, inclOk, inclFin, opSees,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, evars, gvars>>

WriteSigned(p) ==
  /\ CHAIN = "solana" /\ pc[p] = "sigmem"
  /\ LET a == cur[p] IN
     IF jIntent[a[1]] /\ jTerm[a[1]] = "open" /\ jArmed[a] /\ jVerdict[a] = "none"
        /\ ~lwOpen[a] /\ ~wOpen[a[1]]                                     \* WATCH_OPEN refuses
     THEN /\ jSigned' = [jSigned EXCEPT ![a] = TRUE]
          /\ pc' = [pc EXCEPT ![p] = "signed"]
          /\ DW("signed", a[1], a)
          /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jVerdict, jTerm, jFill, acctB, acctS, held,
                         xvars, cur>>
     ELSE /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]   \* signed() refused: no send
          /\ UNCHANGED <<jvars, wvars, gvars>>
  /\ UNCHANGED <<bvars, mem, nvars, evars>>

SendS(p) ==                     \* one attempt, one signature, however often the bytes go out
  /\ CHAIN = "solana" /\ pc[p] = "signed"
  /\ LET a == cur[p] IN
     \E acc \in BOOLEAN, r \in {"timeout", "other"} :   \* resending the same bytes is this same step
       /\ accepted' = [accepted EXCEPT ![a] = @ \/ acc]
       /\ timeoutSeen' = [timeoutSeen EXCEPT ![a] = @ \/ (r = "timeout" /\ acc)]
       /\ pc' = [pc EXCEPT ![p] = "sent"]
       /\ IF MUTANT = "abort_on_timeout" /\ r = "timeout"
            THEN /\ jTerm' = [jTerm EXCEPT ![a[1]] = "ABORTED"]
                 /\ DW("mark", a[1], NoneA)
            ELSE UNCHANGED <<jTerm, wvars, gvars>>
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jFill, acctB, acctS, held, xvars,
                 bvars, cur, mem, handed, incl, inclOk, inclFin, opSees, sIncl, sOk, sFin, tipPast,
                 expired, opSeesS, opExpS, evars>>

AfterSent(p) ==
  /\ pc[p] = "sent"
  /\ \E more \in BOOLEAN :
       IF more /\ cur[p][2] # "swap"
       THEN /\ pc' = [pc EXCEPT ![p] = "hasI"] /\ cur' = [cur EXCEPT ![p] = <<cur[p][1], "none">>]
       ELSE /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]
  /\ UNCHANGED <<jvars, bvars, wvars, mem, nvars, evars, gvars>>

-----------------------------------------------------------------------------
(* Resolver: reads the chain through both operators, writes journal rows, never sends *)

AccountB ==
  /\ CHAIN = "base" /\ AgreedFC
  /\ LET new == {n \in Nonces : BothSee(n) /\ n \notin acctB}
         orphans == {n \in new : Orphan(n)} IN
     /\ new # {}
     /\ acctB' = acctB \cup new
     /\ held' = IF orphans # {} THEN held \cup {i \in Intents : jIntent[i] /\ jTerm[i] = "open"} ELSE held
     /\ torn' = FALSE /\ tornIntent' = tornIntent /\ last' = <<"cursor", "none", NoneA>>
     /\ sealedAfterTorn' = (sealedAfterTorn \/ torn)
     /\ orphanAdopted' = (orphanAdopted \/ \E n \in orphans : incl[n] \in lostArmed)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctS, xvars, bvars,
                 pvars, nvars, evars, crashMid, gapArm, armUnacct, lostArmed, inclCount, lateLand>>

AccountS ==
  /\ CHAIN = "solana"
  /\ LET new == {a \in Attempts : (\A o \in Ops : opSeesS[o][a]) /\ a \notin acctS}
         orphans == {a \in new : OrphanS(a)} IN
     /\ new # {}
     /\ acctS' = acctS \cup new
     /\ held' = IF orphans # {} THEN held \cup {i \in Intents : jIntent[i] /\ jTerm[i] = "open"} ELSE held
     /\ torn' = FALSE /\ tornIntent' = tornIntent /\ last' = <<"cursor", "none", NoneA>>
     /\ sealedAfterTorn' = (sealedAfterTorn \/ torn)
     /\ orphanAdopted' = (orphanAdopted \/ orphans \cap lostArmed # {})
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, xvars, bvars,
                 pvars, nvars, evars, crashMid, gapArm, armUnacct, lostArmed, inclCount, lateLand>>

(* ---- The watch (phase II 4.6; closes phase I finding R-1) ----
   Needed before the swap-never-armed verdicts (NEVER_ARMED, APPROVE_ONLY) and before NEVER_SENT.
   Base: the bound is the latest count at the watch, raised to one past every journaled armed nonce
   before the watch row; released when both operators' finalized count passes it. Solana: released
   when the finalized height passes the lastValidBlockHeight of the newest blockhash at the watch.
   Relationally: every attempt of the intent armed before the watch is expired on both operators'
   finalized views (an over-approximation of the real release: it may only release sooner). *)
SwapArmed(i) == jArmed[<<i, "swap">>]
ArmedLegs(i) == {l \in Legs : jArmed[<<i, l>>]}
LegV(i, l) == jVerdict[<<i, l>>]
NeedsWatch(i) == jIntent[i] /\ jTerm[i] = "open" /\ ~SwapArmed(i) /\ \A l \in ArmedLegs(i) : LegV(i, l) # "none"
WBound == MaxOf({LC} \cup {aNonce[b] + 1 : b \in {c \in Attempts : jArmed[c] /\ aNonce[c] \in Nonces}})
WatchReleasable(i) ==
  IF CHAIN = "base" THEN AgreedFC /\ wB[i] \in Nonces /\ BothSee(wB[i])
  ELSE \A a \in wCov[i] : \A o \in Ops : opExpS[o][a]

WatchOpen(i) ==
  /\ ~wOpen[i] /\ NeedsWatch(i)
  /\ wOpen' = [wOpen EXCEPT ![i] = TRUE]
  /\ wB' = IF CHAIN = "base" THEN [wB EXCEPT ![i] = WBound] ELSE wB
  /\ wCov' = IF CHAIN = "solana"
               THEN [wCov EXCEPT ![i] = {a \in Attempts : a[1] = i /\ (jArmed[a] \/ a \in lostArmed)}]
               ELSE wCov
  /\ DW("watch", i, NoneA)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held,
                 wRel, lwOpen, lwRel, liveRefused, bvars, pvars, nvars, evars>>

WatchRelease(i) ==
  /\ wOpen[i] /\ ~wRel[i] /\ jTerm[i] = "open" /\ WatchReleasable(i)
  /\ wRel' = [wRel EXCEPT ![i] = TRUE]
  /\ DW("release", i, NoneA)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held,
                 wOpen, wB, wCov, lwOpen, lwRel, liveRefused, bvars, pvars, nvars, evars>>

LegWatchOpen(a) ==              \* Solana leg armed, no SIGNED row
  /\ CHAIN = "solana" /\ jArmed[a] /\ jVerdict[a] = "none" /\ jTerm[a[1]] = "open"
  /\ ~jSigned[a] /\ ~lwOpen[a]
  /\ lwOpen' = [lwOpen EXCEPT ![a] = TRUE]
  /\ DW("lwatch", a[1], a)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held,
                 wOpen, wRel, wB, wCov, lwRel, liveRefused, bvars, pvars, nvars, evars>>

LegWatchRelease(a) ==
  /\ CHAIN = "solana" /\ lwOpen[a] /\ ~lwRel[a] /\ jTerm[a[1]] = "open"
  /\ \A o \in Ops : opExpS[o][a]
  /\ lwRel' = [lwRel EXCEPT ![a] = TRUE]
  /\ DW("lrelease", a[1], a)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, jFill, acctB, acctS, held,
                 wOpen, wRel, wB, wCov, lwOpen, liveRefused, bvars, pvars, nvars, evars>>

(* A recorded orphan whose message is byte-identical to an armed, unsigned leg's message IS that
   leg's attempt (lost SIGNED row): the resolver writes the SIGNED row from it. *)
AdoptS(a) ==
  /\ CHAIN = "solana" /\ jArmed[a] /\ jVerdict[a] = "none" /\ jTerm[a[1]] = "open" /\ ~jSigned[a]
  /\ a \in acctS /\ \A o \in Ops : opSeesS[o][a]
  /\ jSigned' = [jSigned EXCEPT ![a] = TRUE]
  /\ DW("signed", a[1], a)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jVerdict, jTerm, jFill, acctB, acctS, held, xvars,
                 bvars, pvars, nvars, evars>>

SetVerdict(a, v) ==
  /\ jVerdict' = [jVerdict EXCEPT ![a] = v]
  /\ DW("verdict", a[1], a)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jTerm, jFill, acctB, acctS, held, xvars,
                 bvars, pvars, nvars, evars>>

Resolvable(a) == jArmed[a] /\ jVerdict[a] = "none" /\ jTerm[a[1]] = "open"

(* Base rule 5.2: finalized count agreed by both; nonce n consumed at finalized; content; receipt *)
BaseVerdict(a) == LET n == aNonce[a] IN
                  IF incl[n] = a THEN (IF inclOk[n] THEN "CONFIRMED" ELSE "FAILED") ELSE "CONSUMED"

ResolveB(a) ==
  /\ CHAIN = "base" /\ Resolvable(a) /\ AgreedFC
  /\ aNonce[a] \in Nonces /\ BothSee(aNonce[a])
  /\ SetVerdict(a, BaseVerdict(a))

(* mutant _failed_unfinalized: FAILED from a receipt above finalized *)
FailedUnfinalizedB(a) ==
  /\ MUTANT = "failed_unfinalized" /\ CHAIN = "base" /\ Resolvable(a)
  /\ aNonce[a] \in Nonces /\ incl[aNonce[a]] = a /\ ~inclOk[aNonce[a]] /\ ~inclFin[aNonce[a]]
  /\ SetVerdict(a, "FAILED")

(* Solana rule 5.1. Step 1: finalized status on both. Steps 2-3: expired at finalized on both,
   then a status read at a context slot >= S on both. ExpS guarantees an operator whose view is
   past the last valid height already sees any inclusion, which is why the order is safe. *)
ResolveS(a) ==
  /\ CHAIN = "solana" /\ Resolvable(a) /\ jSigned[a]
  /\ \/ /\ \A o \in Ops : opSeesS[o][a]
        /\ SetVerdict(a, IF sOk[a] THEN "CONFIRMED" ELSE "FAILED")
     \/ /\ \A o \in Ops : opExpS[o][a]
        /\ \A o \in Ops : ~opSeesS[o][a]
        /\ SetVerdict(a, "DROPPED")

FailedUnfinalizedS(a) ==
  /\ MUTANT = "failed_unfinalized" /\ CHAIN = "solana" /\ Resolvable(a) /\ jSigned[a]
  /\ sIncl[a] /\ ~sOk[a] /\ ~sFin[a]
  /\ SetVerdict(a, "FAILED")

(* mutant _status_before_expiry: a status read taken before the expiry read is reused *)
StatusEarly(o, a) ==
  /\ MUTANT = "status_before_expiry" /\ CHAIN = "solana" /\ jSigned[a]
  /\ nullSeen' = [nullSeen EXCEPT ![o][a] = ~opSeesS[o][a]]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, nvars, liar, budget, gvars>>
DroppedFromEarlyStatus(a) ==
  /\ MUTANT = "status_before_expiry" /\ CHAIN = "solana" /\ Resolvable(a) /\ jSigned[a]
  /\ \A o \in Ops : nullSeen[o][a] /\ opExpS[o][a]
  /\ SetVerdict(a, "DROPPED")

(* mutant _single_operator: expiry from one operator, status from the other (stale or lying) *)
DroppedSingle(a) ==
  /\ MUTANT = "single_operator" /\ CHAIN = "solana" /\ Resolvable(a) /\ jSigned[a]
  /\ \E o1, o2 \in Ops : opExpS[o1][a] /\ (~opSeesS[o2][a] \/ o2 = liar)
  /\ SetVerdict(a, "DROPPED")

(* Solana leg armed but never signed: nothing was broadcast (C4, C5s), once the leg's watch is
   released and an accounting pass after it holds nothing (a lost SIGNED row whose tx landed is an
   orphan first). Mutant _no_watch: no released watch needed. *)
NeverSent(a) ==
  /\ CHAIN = "solana" /\ Resolvable(a) /\ ~jSigned[a]
  /\ AccountedNow /\ a[1] \notin held
  /\ (lwRel[a] \/ MUTANT = "no_watch")
  /\ SetVerdict(a, "NEVER_SENT")

(* mutant _resend_on_unknown: on UNKNOWN the resolver arms and sends again *)
ResendOnUnknown(a) ==
  /\ MUTANT = "resend_on_unknown" /\ Resolvable(a) /\ handed[a] >= 1
  /\ handed' = [handed EXCEPT ![a] = @ + 1]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, accepted, timeoutSeen, incl, inclOk, inclFin, opSees,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, evars, gvars>>

(* section 5.3, with the watch: the swap-never-armed verdicts need a released watch and no hold *)
WatchOK(i) == wRel[i] \/ MUTANT = "no_watch"
Decision(i) ==
  IF \E l \in ArmedLegs(i) : LegV(i, l) = "none" THEN "open"
  ELSE IF SwapArmed(i)
    THEN IF LegV(i, "swap") = "CONFIRMED" THEN "COMMITTED" ELSE "ABORTED"
  ELSE IF i \notin held /\ WatchOK(i)
    THEN IF ArmedLegs(i) = {} THEN "NEVER_ARMED" ELSE "APPROVE_ONLY"
  ELSE "open"

Mark(i) ==
  /\ jIntent[i] /\ jTerm[i] = "open" /\ Decision(i) # "open"
  /\ Decision(i) \in {"NEVER_ARMED", "APPROVE_ONLY"} => AccountedNow  \* accounting after the release
  /\ jTerm' = [jTerm EXCEPT ![i] = IF Decision(i) = "COMMITTED" THEN "COMMITTED" ELSE "ABORTED"]
  /\ DW("mark", i, NoneA)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jFill, acctB, acctS, held, xvars,
                 bvars, pvars, nvars, evars>>

(* item 14: book a COMMITTED fill once; the intent id is inside the book write (C11, C12) *)
Book(i) ==
  /\ MUTANT # "book_on_submitted"
  /\ jTerm[i] = "COMMITTED" /\ ~jFill[i] /\ i \notin bookIds
  /\ jBook' = [jBook EXCEPT ![i] = @ + 1] /\ bookIds' = bookIds \cup {i}
  /\ UNCHANGED <<jvars, paper, wvars, pvars, nvars, evars, gvars>>
BookMutant(i) ==               \* mutant: books on a submitted swap, and does not look for its id
  /\ MUTANT = "book_on_submitted" /\ ~jFill[i] /\ handed[<<i, "swap">>] > 0
  /\ jBook' = [jBook EXCEPT ![i] = @ + 1] /\ bookIds' = bookIds \cup {i}
  /\ UNCHANGED <<jvars, paper, wvars, pvars, nvars, evars, gvars>>
FillApplied(i) ==
  /\ jTerm[i] = "COMMITTED" /\ i \in bookIds /\ ~jFill[i]
  /\ jFill' = [jFill EXCEPT ![i] = TRUE]
  /\ DW("fill", i, NoneA)
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jTerm, acctB, acctS, held, xvars,
                 bvars, pvars, nvars, evars>>

-----------------------------------------------------------------------------
(* Environment *)

Crash(p) ==
  /\ budget.crash > 0 /\ pc[p] # "idle"
  /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]
  /\ budget' = [budget EXCEPT !.crash = @ - 1]
  /\ crashMid' = IF pc[p] \in {"sent", "signed"} THEN crashMid \cup {cur[p][1]} ELSE crashMid
  /\ UNCHANGED <<jvars, bvars, wvars, mem, nvars, liar, nullSeen, gapArm, armUnacct, sealedAfterTorn,
                 orphanAdopted, lostArmed, inclCount, lateLand>>

(* a crash in the middle of a durable write leaves a partial last record (C1, C3) *)
TornWrite(p) ==
  /\ budget.torn > 0 /\ ~torn
  /\ \/ pc[p] = "hasI"                     \* tearing the ARMED append
     \/ pc[p] = "sigmem"                   \* tearing the SIGNED append
  /\ torn' = TRUE /\ tornIntent' = cur[p][1] /\ last' = last
  /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = NoneA]
  /\ budget' = [budget EXCEPT !.torn = @ - 1]
  /\ UNCHANGED <<jvars, bvars, mem, nvars, liar, nullSeen, gvars>>
TornResolverWrite(i) ==                    \* the resolver dies while writing a row for i
  /\ budget.torn > 0 /\ ~torn /\ jIntent[i] /\ jTerm[i] = "open"
  /\ torn' = TRUE /\ tornIntent' = i /\ last' = last
  /\ budget' = [budget EXCEPT !.torn = @ - 1]
  /\ UNCHANGED <<jvars, bvars, pvars, nvars, liar, nullSeen, gvars>>
(* mutant _seal_drops_mark: the sealed partial record is read as a valid ABORTED mark *)
SealReadsTornAsMark ==
  /\ MUTANT = "seal_drops_mark" /\ torn /\ tornIntent \in Intents /\ jTerm[tornIntent] = "open"
  /\ jTerm' = [jTerm EXCEPT ![tornIntent] = "ABORTED"]
  /\ torn' = FALSE /\ tornIntent' = tornIntent /\ last' = last
  /\ UNCHANGED <<written, jIntent, jArmed, aNonce, jSigned, jVerdict, jFill, acctB, acctS, held, xvars,
                 bvars, pvars, nvars, evars, gvars>>

(* Power loss drops the last flushed row, whatever state its transaction is in. Phase I restricted
   a lost ARMED / SIGNED row to one whose transaction was off the network or finalized (finding
   R-1); phase II lifts that: the row may be lost while its transaction is still pending. *)
LoseTail ==
  /\ budget.lose > 0 /\ last[1] # "none" /\ \A p \in Procs : pc[p] = "idle"   \* a power loss: everything restarted
  /\ LET k == last[1] i == last[2] a == last[3] IN
     /\ jIntent' = IF k = "intent" THEN [jIntent EXCEPT ![i] = FALSE] ELSE jIntent
     /\ jArmed' = IF k = "armed" THEN [jArmed EXCEPT ![a] = FALSE] ELSE jArmed
     /\ jSigned' = IF k = "signed" THEN [jSigned EXCEPT ![a] = FALSE] ELSE jSigned
     /\ jVerdict' = IF k = "verdict" THEN [jVerdict EXCEPT ![a] = "none"] ELSE jVerdict
     /\ jTerm' = IF k = "mark" THEN [jTerm EXCEPT ![i] = "open"] ELSE jTerm
     /\ jFill' = IF k = "fill" THEN [jFill EXCEPT ![i] = FALSE] ELSE jFill
     /\ wOpen' = IF k = "watch" THEN [wOpen EXCEPT ![i] = FALSE] ELSE wOpen
     /\ wB' = IF k = "watch" THEN [wB EXCEPT ![i] = -1] ELSE wB
     /\ wCov' = IF k = "watch" THEN [wCov EXCEPT ![i] = {}] ELSE wCov
     /\ wRel' = IF k = "release" THEN [wRel EXCEPT ![i] = FALSE] ELSE wRel
     /\ lwOpen' = IF k = "lwatch" THEN [lwOpen EXCEPT ![a] = FALSE] ELSE lwOpen
     /\ lwRel' = IF k = "lrelease" THEN [lwRel EXCEPT ![a] = FALSE] ELSE lwRel
     /\ lostArmed' = IF k \in {"armed", "signed"} THEN lostArmed \cup {a} ELSE lostArmed
  /\ last' = <<"none", "none", NoneA>>
  /\ budget' = [budget EXCEPT !.lose = @ - 1]
  /\ UNCHANGED <<written, aNonce, acctB, acctS, held, liveRefused, bvars, torn, tornIntent, pvars,
                 nvars, liar, nullSeen, crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted,
                 inclCount, lateLand>>

LandsLate(a) == IF a \in lostArmed /\ (wOpen[a[1]] \/ lwOpen[a]) THEN lateLand \cup {a[1]} ELSE lateLand

(* --- Base chain (A-1: at most one transaction per nonce; nonces in order) --- *)
IncludeB(a) ==
  /\ CHAIN = "base" /\ accepted[a] /\ ~Included(a) /\ aNonce[a] \in Nonces
  /\ incl[aNonce[a]] = NoneA /\ \A m \in Nonces : m < aNonce[a] => incl[m] # NoneA
  /\ \E ok \in BOOLEAN :
       /\ incl' = [incl EXCEPT ![aNonce[a]] = a] /\ inclOk' = [inclOk EXCEPT ![aNonce[a]] = ok]
  /\ inclCount' = [inclCount EXCEPT ![a] = @ + 1]
  /\ lateLand' = LandsLate(a)
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, inclFin, opSees,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, evars,
                 crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted, lostArmed>>
ForeignB(n) ==
  /\ CHAIN = "base" /\ budget.foreign > 0
  /\ incl[n] = NoneA /\ \A m \in Nonces : m < n => incl[m] # NoneA
  /\ incl' = [incl EXCEPT ![n] = ForeignA] /\ inclOk' = [inclOk EXCEPT ![n] = TRUE]
  /\ budget' = [budget EXCEPT !.foreign = @ - 1]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, inclFin, opSees,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, liar, nullSeen, gvars>>
FinalizeB(n) ==
  /\ CHAIN = "base" /\ incl[n] # NoneA /\ ~inclFin[n] /\ \A m \in Nonces : m < n => inclFin[m]
  /\ inclFin' = [inclFin EXCEPT ![n] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, opSees,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, evars, gvars>>
ReorgB(n) ==                   \* inclusion above finalized is undone; the transaction stays in the pool
  /\ CHAIN = "base" /\ budget.reorg > 0 /\ incl[n] # NoneA /\ ~inclFin[n]
  /\ \A m \in Nonces : m > n => incl[m] = NoneA
  /\ incl' = [incl EXCEPT ![n] = NoneA]
  /\ inclCount' = IF incl[n] \in Attempts THEN [inclCount EXCEPT ![incl[n]] = @ - 1] ELSE inclCount
  /\ budget' = [budget EXCEPT !.reorg = @ - 1]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, inclOk, inclFin, opSees,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, liar, nullSeen,
                 crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted, lostArmed, lateLand>>
SeeB(o, n) ==                  \* an operator's finalized view advances (until then it is stale)
  /\ CHAIN = "base" /\ inclFin[n] /\ ~opSees[o][n] /\ \A m \in Nonces : m < n => opSees[o][m]
  /\ opSees' = [opSees EXCEPT ![o][n] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, evars, gvars>>

(* --- Solana chain (A-3: processed only at height <= last valid height; one signature once) --- *)
IncludeS(a) ==
  /\ CHAIN = "solana" /\ accepted[a] /\ ~sIncl[a] /\ ~tipPast[a]
  /\ \E ok \in BOOLEAN : sIncl' = [sIncl EXCEPT ![a] = TRUE] /\ sOk' = [sOk EXCEPT ![a] = ok]
  /\ inclCount' = [inclCount EXCEPT ![a] = @ + 1]
  /\ lateLand' = LandsLate(a)
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sFin, tipPast, expired, opSeesS, opExpS, evars,
                 crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted, lostArmed>>
FinalizeS(a) ==
  /\ CHAIN = "solana" /\ sIncl[a] /\ ~sFin[a]
  /\ sFin' = [sFin EXCEPT ![a] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sIncl, sOk, tipPast, expired, opSeesS, opExpS, evars, gvars>>
ReorgS(a) ==
  /\ CHAIN = "solana" /\ budget.reorg > 0 /\ sIncl[a] /\ ~sFin[a]
  /\ sIncl' = [sIncl EXCEPT ![a] = FALSE]
  /\ inclCount' = [inclCount EXCEPT ![a] = @ - 1]
  /\ budget' = [budget EXCEPT !.reorg = @ - 1]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sOk, sFin, tipPast, expired, opSeesS, opExpS, liar, nullSeen,
                 crashMid, gapArm, armUnacct, sealedAfterTorn, orphanAdopted, lostArmed, lateLand>>
TipPass(a) ==                  \* the processed tip passes the attempt's last valid height
  /\ CHAIN = "solana" /\ (jArmed[a] \/ a \in lostArmed) /\ ~tipPast[a]
  /\ tipPast' = [tipPast EXCEPT ![a] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sIncl, sOk, sFin, expired, opSeesS, opExpS, evars, gvars>>
ExpireS(a) ==                  \* finalized passes it: every block at or below it is final
  /\ CHAIN = "solana" /\ tipPast[a] /\ ~expired[a] /\ (sIncl[a] => sFin[a])
  /\ expired' = [expired EXCEPT ![a] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sIncl, sOk, sFin, tipPast, opSeesS, opExpS, evars, gvars>>
SeeS(o, a) ==
  /\ CHAIN = "solana" /\ sFin[a] /\ ~opSeesS[o][a]
  /\ opSeesS' = [opSeesS EXCEPT ![o][a] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sIncl, sOk, sFin, tipPast, expired, opExpS, evars, gvars>>
ExpS(o, a) ==                  \* a view past the last valid height already holds any inclusion
  /\ CHAIN = "solana" /\ expired[a] /\ ~opExpS[o][a] /\ (sIncl[a] => opSeesS[o][a])
  /\ opExpS' = [opExpS EXCEPT ![o][a] = TRUE]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, incl, inclOk, inclFin,
                 opSees, sIncl, sOk, sFin, tipPast, expired, opSeesS, evars, gvars>>

Lie(o) ==                      \* one operator may answer wrongly (A-5: two orgs never agree on it)
  /\ budget.lie > 0 /\ liar = NoOp
  /\ liar' = o /\ budget' = [budget EXCEPT !.lie = @ - 1]
  /\ UNCHANGED <<jvars, bvars, wvars, pvars, nvars, nullSeen, gvars>>

-----------------------------------------------------------------------------
ProcStep(p) ==
  \/ \E i \in Intents : WriteIntent(p, i) \/ Join(p, i)
  \/ \E l \in Legs : Arm(p, l) \/ ArmCheckNoLock(p, l) \/ SignEarly(p, l)
  \/ ArmRefused(p) \/ ArmWriteNoLock(p) \/ ArmLate(p) \/ RefuseLive(p) \/ PaperFill(p)
  \/ SignSendB(p) \/ SignS(p) \/ WriteSigned(p) \/ SendS(p) \/ AfterSent(p)

ResolverStep ==
  \/ AccountB \/ AccountS
  \/ \E i \in Intents : WatchOpen(i) \/ WatchRelease(i)
  \/ \E a \in Attempts : ResolveB(a) \/ ResolveS(a) \/ NeverSent(a)
                         \/ LegWatchOpen(a) \/ LegWatchRelease(a) \/ AdoptS(a)
                         \/ FailedUnfinalizedB(a) \/ FailedUnfinalizedS(a)
                         \/ DroppedFromEarlyStatus(a) \/ DroppedSingle(a) \/ ResendOnUnknown(a)
  \/ \E o \in Ops, a \in Attempts : StatusEarly(o, a)
  \/ \E i \in Intents : Mark(i) \/ Book(i) \/ BookMutant(i) \/ FillApplied(i)

EnvStep ==
  \/ \E p \in Procs : Crash(p) \/ TornWrite(p)
  \/ \E i \in Intents : TornResolverWrite(i)
  \/ SealReadsTornAsMark \/ LoseTail
  \/ \E a \in Attempts : IncludeB(a) \/ IncludeS(a) \/ FinalizeS(a) \/ ReorgS(a) \/ TipPass(a) \/ ExpireS(a)
  \/ \E n \in Nonces : ForeignB(n) \/ FinalizeB(n) \/ ReorgB(n)
  \/ \E o \in Ops : Lie(o) \/ (\E n \in Nonces : SeeB(o, n)) \/ (\E a \in Attempts : SeeS(o, a) \/ ExpS(o, a))

Next == (\E p \in Procs : ProcStep(p)) \/ ResolverStep \/ EnvStep

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Liveness. Fairness on operator replies, finalization and the resolver; for Base, the
   assumption that some transaction with a stuck or watched nonce is eventually included
   (ASSUMPTION, formal specification O-1 / O-2 and phase II 4.6 "Cost": without a deadline, a
   self-send or another Base trade nothing else ends it). *)
NonceFill(n) ==
  /\ CHAIN = "base" /\ incl[n] = NoneA /\ \A m \in Nonces : m < n => incl[m] # NoneA
  /\ \/ \E a \in Attempts : jArmed[a] /\ aNonce[a] = n /\ jVerdict[a] = "none"
     \/ \E i \in Intents : wOpen[i] /\ ~wRel[i] /\ jTerm[i] = "open" /\ wB[i] = n
  /\ \/ \E a \in Attempts : IncludeB(a)
     \/ /\ incl' = [incl EXCEPT ![n] = ForeignA] /\ inclOk' = [inclOk EXCEPT ![n] = TRUE]
        /\ UNCHANGED <<jvars, bvars, wvars, pvars, handed, accepted, timeoutSeen, inclFin, opSees,
                       sIncl, sOk, sFin, tipPast, expired, opSeesS, opExpS, evars, gvars>>

Fairness ==
  /\ WF_vars(ResolverStep)
  /\ \A n \in Nonces : WF_vars(FinalizeB(n)) /\ WF_vars(NonceFill(n))
  /\ \A o \in Ops : \A n \in Nonces : WF_vars(SeeB(o, n))
  /\ \A a \in Attempts : WF_vars(FinalizeS(a)) /\ WF_vars(TipPass(a)) /\ WF_vars(ExpireS(a))
  /\ \A o \in Ops : \A a \in Attempts : WF_vars(SeeS(o, a)) /\ WF_vars(ExpS(o, a))
  /\ \A p \in Procs : WF_vars(ProcStep(p))

LiveSpec == Spec /\ Fairness

Live == \A i \in Intents : jIntent[i] ~> (jTerm[i] # "open" \/ i \in held)

-----------------------------------------------------------------------------
(* Safety invariants *)

OneAttempt == \A a \in Attempts : handed[a] <= 1
OneIncluded == \A a \in Attempts : inclCount[a] <= 1
ArmBeforeSign == \A a \in Attempts : handed[a] > 0 => (jArmed[a] \/ a \in lostArmed)
NoFalseAbort == \A i \in Intents : jTerm[i] = "ABORTED" =>
                  /\ ~IncludedOk(<<i, "swap">>)
                  /\ ~CanStill(<<i, "swap">>)
NoFalseCommit == \A i \in Intents : jTerm[i] = "COMMITTED" => IncludedOkFin(<<i, "swap">>)
NoGap == ~gapArm
Accounted == ~armUnacct
BookOnce == \A i \in Intents : jBook[i] <= 1
(* phase II *)
NoAbortWhilePending == \A i \in Intents : jTerm[i] = "ABORTED" => \A l \in Legs : ~CanStill(<<i, l>>)
LiveNeverPapers == paper = {}
OneAttemptAcrossCopies == \A i, j \in Intents : \A l \in Legs :
                            (i # j /\ Dec(i) = Dec(j)) => handed[<<i, l>>] + handed[<<j, l>>] <= 1

ResolverSilent == [][ResolverStep => UNCHANGED nvars]_vars
Absorbing == [][\A i \in Intents : (jTerm[i] # "open" /\ jTerm'[i] # "open") => jTerm'[i] = jTerm[i]]_vars

Safety == OneAttempt /\ OneIncluded /\ ArmBeforeSign /\ NoFalseAbort /\ NoFalseCommit
          /\ NoGap /\ Accounted /\ BookOnce
          /\ NoAbortWhilePending /\ LiveNeverPapers /\ OneAttemptAcrossCopies

(* Witnesses: each is the negation of something that must be reachable *)
W_confirmed == ~(\E i \in crashMid : jTerm[i] = "COMMITTED")
W_dropped == ~(\E a \in Attempts : jVerdict[a] = "DROPPED" /\ ~accepted[a])
W_foreign == ~(\E a \in Attempts : jVerdict[a] = "CONSUMED" /\ incl[aNonce[a]] = ForeignA)
W_timeout_included == ~(\E a \in Attempts : timeoutSeen[a] /\ Included(a))
W_torn == ~sealedAfterTorn
W_orphan == ~orphanAdopted
(* phase II *)
W_late_land == ~(\E i \in lateLand : i \in held /\ jTerm[i] = "COMMITTED")
W_other_release == ~(\E i \in Intents : wRel[i] /\ wB[i] \in Nonces /\ incl[wB[i]] \in Attempts
                                        /\ incl[wB[i]][1] # i)
W_live_refuses == ~(LiveNoExec /\ written = Intents /\ written \subseteq liveRefused
                    /\ (\A i \in Intents : jTerm[i] = "ABORTED") /\ paper = {})

Sym == Permutations(Procs) \cup Permutations(Ops) \cup Permutations(Intents)
=============================================================================
