------------------------------ MODULE TrimBook ------------------------------
(***************************************************************************)
(* Model profit book, formal specification,  *)
(* as corrected by section 11 (C-1, C-3, C-4, C-5).                        *)
(*                                                                         *)
(* The book is an append-only journal of keyed rows (OPENING, CREDIT,      *)
(* RESERVE, DEBIT, RELEASE, SHADOW). The projection (locked_profit.json    *)
(* plus locked_atoms / reserved_atoms / book_seq) is written under the     *)
(* ledger lock, in one step, as the fold of the journal up to book_seq.    *)
(* Reservations are keyed by a reservation id that the buy's tag carries   *)
(* (C-4). A shadow trim appends a SHADOW row that the fold counts and      *)
(* never adds to a claim (C-3). catch_up runs on cycle start and again at  *)
(* exit, also after an early return (C-1). OPENING rows are in the initial *)
(* journal: the owner ceremony (C-5) is outside this model.                *)
(*                                                                         *)
(* Environment: model resolves an intent COMMITTED (with its fill) or   *)
(* ABORTED at any later step, in any order, or never (safety); Replay      *)
(* re-delivers any booked fact; Crash kills the book process, also between *)
(* a journal append and the projection write; a GET runs at any step;      *)
(* shadow trims fire at any step; chain USDC moves only by confirmed fills.*)
(* A buy spends at most its reservation (the executor's amount-in limit is *)
(* the reserved amount); its target is what the engine meant to spend.     *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (section 4.5 mutant table) or      *)
(* "none".                                                                 *)
(*                                                                         *)
(* Action -> implementing function (contract names, suite / N3):         *)
(*   Put             profit_book.append (journal lock, fold, key check)    *)
(*   CatchUpBook     profit_book.catch_up: CREDIT / DEBIT / RELEASE        *)
(*   CatchUpRelease  profit_book.catch_up: reservation with no tagged      *)
(*                   intent whose buy call has returned (C-4)              *)
(*   FinishCatchUp   profit_book.catch_up: projection write to book_seq    *)
(*   ApplyProjection profit_book: projection write after reserve           *)
(*   CycleStart      pt_cycle_hooks.note_cycle_lock_held(True) (C-1)       *)
(*   Exit            the registered exit handler (end or early return)     *)
(*   IssueTrim       run_profit_taking sell under tag PROFIT_TRIM          *)
(*   Reserve         profit_book.reserve(reservation_id, ...)              *)
(*   IssueBuy        redeployment_engine buy under tag REDEPLOY_BUY with   *)
(*                   reservation_id (C-4); BuyRefused = call returned with *)
(*                   no intent                                             *)
(*   Shadow          profit_book.record_shadow (SHADOW row, C-3)           *)
(*   Get             GET /api/redeployment and the pot-provenance reader   *)
(*                   (C-6): a pure read                                    *)
(*   Resolve         model resolver (intent_lifecycle terminal row)     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS Tokens, Intents, Res, Shadows, MaxAmt, OpenAmt, Slack, CrashBudget,
          MUTANT, NoTok, NoRes

ASSUME MUTANT \in {"none", "credit_on_submitted", "no_dedupe", "projection_first",
                   "get_debits", "debit_target", "shadow_credits",
                   "ignore_reservation", "no_release"}
ASSUME MaxAmt \in Nat \ {0} /\ OpenAmt \in Nat /\ Slack \in Nat /\ CrashBudget \in Nat

Amts == 1..MaxAmt

VARIABLES
  journal,      \* the book journal: a sequence of rows (source of truth)
  proj,         \* the projection: [locked, reserved, shadow, seq]
  intent,       \* model view of each intent and its book tag
  chain,        \* attested USDC atoms on the chain
  phase,        \* the book process: "down", "start", "work", "exit"
  pend,         \* mutant projection_first only: a row whose append is still to come
  resLive,      \* reservation whose maker's buy call has not returned yet
  crashes,      \* crash budget left
  (* ghosts for the properties and witnesses *)
  replayNoop, openAtExit, crashedBehind, recovered

ghosts == <<replayNoop, openAtExit, crashedBehind, recovered>>
vars == <<journal, proj, intent, chain, phase, pend, resLive, crashes, ghosts>>

-----------------------------------------------------------------------------
(* Rows, the fold and the projection view *)

Row(k, key, t, a, r) == [kind |-> k, key |-> key, tok |-> t, amt |-> a, res |-> r]
NoRow == Row("NONE", <<"NONE", "none">>, NoTok, 0, NoRes)

Zero == [locked |-> [t \in Tokens |-> 0], ropen |-> [r \in Res |-> 0],
         rtok |-> [r \in Res |-> NoTok], shadow |-> 0]

ApplyRow(F, row) ==
  CASE row.kind \in {"OPENING", "CREDIT"} -> [F EXCEPT !.locked[row.tok] = @ + row.amt]
    [] row.kind = "RESERVE" -> [F EXCEPT !.ropen[row.res] = row.amt, !.rtok[row.res] = row.tok]
    [] row.kind = "DEBIT"   -> [F EXCEPT !.locked[row.tok] = @ - row.amt, !.ropen[row.res] = 0]
    [] row.kind = "RELEASE" -> [F EXCEPT !.ropen[row.res] = 0]
    [] row.kind = "SHADOW"  -> [F EXCEPT !.shadow = @ + 1]

RECURSIVE FoldFrom(_, _)
FoldFrom(F, s) == IF s = <<>> THEN F ELSE FoldFrom(ApplyRow(F, Head(s)), Tail(s))
Fold(s) == FoldFrom(Zero, s)

RECURSIVE SumOver(_, _)
SumOver(f, S) == IF S = {} THEN 0
                 ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumOver(f, S \ {x})

Reserved(F, t) == SumOver([r \in Res |-> IF F.rtok[r] = t THEN F.ropen[r] ELSE 0], Res)
View(F, n) == [locked |-> F.locked, reserved |-> [t \in Tokens |-> Reserved(F, t)],
               shadow |-> F.shadow, seq |-> n]

Book == Fold(journal)                                  \* the journal's fold, now
Keys == {journal[k].key : k \in 1..Len(journal)}
Has(key) == key \in Keys
Avail(t) == Book.locked[t] - Reserved(Book, t)
ConsOK == SumOver(Book.locked, Tokens) <= chain        \* conservation() on a fresh view
Min(a, b) == IF a < b THEN a ELSE b

(* profit_book.append: under the journal lock, return the existing row if the key exists *)
Put(row) == journal' = IF Has(row.key) /\ MUTANT # "no_dedupe" THEN journal
                       ELSE Append(journal, row)

-----------------------------------------------------------------------------
(* Intents (model) and the row each terminal fact books *)

NoIntent == [st |-> "NONE", kind |-> "none", tok |-> NoTok, res |-> NoRes,
             cap |-> 0, tgt |-> 0, fill |-> 0]
CommittedBuy(i) == intent[i].kind = "BUY" /\ intent[i].st = "COMMITTED"

DebitAmt(i) == IF MUTANT = "debit_target" THEN intent[i].tgt
               ELSE Min(intent[i].fill, Book.locked[intent[i].tok])      \* B6-4

FactRow(i) ==
  LET x == intent[i] IN
  CASE x.kind = "TRIM" /\ x.st = "COMMITTED" ->
         Row("CREDIT", <<"CREDIT", i>>, x.tok, x.fill, NoRes)            \* B6-2, B6-3
    [] x.kind = "TRIM" /\ x.st = "OPEN" /\ MUTANT = "credit_on_submitted" ->
         Row("CREDIT", <<"CREDIT", i>>, x.tok, MaxAmt, NoRes)            \* the quote
    [] x.kind = "BUY" /\ x.st = "COMMITTED" ->
         Row("DEBIT", <<"DEBIT", i>>, x.tok, DebitAmt(i), x.res)
    [] x.kind = "BUY" /\ x.st = "ABORTED" /\ MUTANT # "no_release" ->
         Row("RELEASE", <<"RELEASE", x.res>>, x.tok, 0, x.res)
    [] OTHER -> NoRow

Needs(i) == FactRow(i).kind # "NONE"
Unbooked(i) == Needs(i) /\ ~Has(FactRow(i).key)

(* C-4: a reservation with no tagged intent, whose maker's buy call returned (or whose maker died) *)
OrphanRes(r) == Book.ropen[r] > 0 /\ ~resLive[r] /\ \A i \in Intents : intent[i].res # r

AtRest == pend = NoRow

(* the owner's OPENING rows, one per token (their order is immaterial) *)
RECURSIVE Openings(_)
Openings(S) == IF S = {} THEN <<>>
               ELSE LET t == CHOOSE u \in S : TRUE
                    IN <<Row("OPENING", <<"OPENING", t>>, t, OpenAmt, NoRes)>> \o Openings(S \ {t})
CatchingUp == phase \in {"start", "exit"}

-----------------------------------------------------------------------------
Init ==
  /\ journal = Openings(Tokens)
  /\ proj = View(Fold(journal), Len(journal))
  /\ intent = [i \in Intents |-> NoIntent]
  /\ chain = Cardinality(Tokens) * OpenAmt + Slack
  /\ phase = "down"
  /\ pend = NoRow
  /\ resLive = [r \in Res |-> FALSE]
  /\ crashes = CrashBudget
  /\ replayNoop = FALSE
  /\ openAtExit = [i \in Intents |-> FALSE]
  /\ crashedBehind = FALSE /\ recovered = FALSE

-----------------------------------------------------------------------------
(* The book process (the cycle) *)

CycleStart ==
  /\ phase = "down"
  /\ phase' = "start"
  /\ UNCHANGED <<journal, proj, intent, chain, pend, resLive, crashes, ghosts>>

CatchUpBook(i) ==
  /\ CatchingUp /\ AtRest /\ Unbooked(i)
  /\ IF MUTANT = "projection_first"
       THEN /\ proj' = View(Fold(Append(journal, FactRow(i))), Len(journal) + 1)
            /\ pend' = FactRow(i)
            /\ UNCHANGED journal
       ELSE /\ Put(FactRow(i))
            /\ UNCHANGED <<proj, pend>>
  /\ UNCHANGED <<intent, chain, phase, resLive, crashes, ghosts>>

PendingAppend ==                                       \* mutant projection_first: the late append
  /\ pend # NoRow
  /\ Put(pend)
  /\ pend' = NoRow
  /\ UNCHANGED <<proj, intent, chain, phase, resLive, crashes, ghosts>>

CatchUpRelease(r) ==
  /\ CatchingUp /\ AtRest /\ OrphanRes(r)
  /\ Put(Row("RELEASE", <<"RELEASE", r>>, Book.rtok[r], 0, r))
  /\ UNCHANGED <<proj, intent, chain, phase, pend, resLive, crashes, ghosts>>

ApplyProjection ==                                     \* mid-cycle (after a reserve); catch_up writes its own
  /\ phase = "work" /\ AtRest /\ proj.seq < Len(journal)
  /\ proj' = View(Book, Len(journal))
  /\ UNCHANGED <<journal, intent, chain, phase, pend, resLive, crashes, ghosts>>

FinishCatchUp ==                                       \* catch_up's last step: projection to the end
  /\ CatchingUp /\ AtRest
  /\ \A i \in Intents : ~Unbooked(i)
  /\ \A r \in Res : ~OrphanRes(r)
  /\ proj' = View(Book, Len(journal))
  /\ phase' = IF phase = "start" THEN "work" ELSE "down"
  /\ openAtExit' = IF phase = "exit"
                     THEN [i \in Intents |-> openAtExit[i] \/ intent[i].st = "OPEN"]
                     ELSE openAtExit
  /\ recovered' = (recovered \/ (crashedBehind /\ proj' = View(Fold(journal), Len(journal))))
  /\ UNCHANGED <<journal, intent, chain, pend, resLive, crashes, replayNoop, crashedBehind>>

IssueTrim(i, t) ==
  /\ phase = "work" /\ intent[i].st = "NONE"
  /\ intent' = [intent EXCEPT ![i] = [NoIntent EXCEPT !.st = "OPEN", !.kind = "TRIM", !.tok = t]]
  /\ UNCHANGED <<journal, proj, chain, phase, pend, resLive, crashes, ghosts>>

Reserve(r, t, a) ==                                    \* B6-5, B6-7
  /\ phase = "work" /\ AtRest /\ ~Has(<<"RESERVE", r>>)
  /\ (MUTANT = "ignore_reservation" \/ Avail(t) >= a)
  /\ ConsOK
  /\ Put(Row("RESERVE", <<"RESERVE", r>>, t, a, r))
  /\ resLive' = [resLive EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<proj, intent, chain, phase, pend, crashes, ghosts>>

IssueBuy(r, i, g) ==                                   \* the tag carries reservation_id r
  /\ phase = "work" /\ resLive[r] /\ intent[i].st = "NONE"
  /\ g \in 1..Book.ropen[r]
  /\ intent' = [intent EXCEPT ![i] = [st |-> "OPEN", kind |-> "BUY", tok |-> Book.rtok[r],
                                      res |-> r, cap |-> Book.ropen[r], tgt |-> g, fill |-> 0]]
  /\ resLive' = [resLive EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<journal, proj, chain, phase, pend, crashes, ghosts>>

BuyRefused(r) ==                                       \* the buy call returned, no intent written
  /\ phase = "work" /\ resLive[r]
  /\ resLive' = [resLive EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<journal, proj, intent, chain, phase, pend, crashes, ghosts>>

BuyReturn(r) == BuyRefused(r) \/ \E i \in Intents, g \in Amts : IssueBuy(r, i, g)

Exit ==                                                \* end of cycle or early return (C-1)
  /\ phase = "work" /\ AtRest /\ \A r \in Res : ~resLive[r]
  /\ phase' = "exit"
  /\ UNCHANGED <<journal, proj, intent, chain, pend, resLive, crashes, ghosts>>

-----------------------------------------------------------------------------
(* Environment *)

Resolve(i) ==                                          \* model; chain USDC moves only here
  /\ intent[i].st = "OPEN"
  /\ \/ /\ intent[i].kind = "TRIM"
        /\ \E f \in Amts : /\ intent' = [intent EXCEPT ![i].st = "COMMITTED", ![i].fill = f]
                           /\ chain' = chain + f
     \/ /\ intent[i].kind = "BUY"
        /\ \E s \in 1..intent[i].cap : /\ intent' = [intent EXCEPT ![i].st = "COMMITTED", ![i].fill = s]
                                       /\ chain' = chain - s
     \/ /\ intent' = [intent EXCEPT ![i].st = "ABORTED"]
        /\ UNCHANGED chain
  /\ UNCHANGED <<journal, proj, phase, pend, resLive, crashes, ghosts>>

Replay(i) ==                                           \* a booked fact delivered again
  /\ AtRest /\ Needs(i) /\ Has(FactRow(i).key)
  /\ Put(FactRow(i))
  /\ replayNoop' = (replayNoop \/ journal' = journal)   \* proj and chain are unchanged below
  /\ UNCHANGED <<proj, intent, chain, phase, pend, resLive, crashes,
                 openAtExit, crashedBehind, recovered>>

(* A second process reads at any step. In the design it writes nothing, so a GET step is a
   stuttering step; GetIsPure is stated on this action, and mutant get_debits makes it write. *)
Get ==
  /\ IF MUTANT = "get_debits" /\ \E i \in Intents : CommittedBuy(i)
       THEN \E i \in {j \in Intents : CommittedBuy(j)} :          \* fact 4: the read replays a debit
              proj' = [proj EXCEPT !.locked[intent[i].tok] = @ - intent[i].fill]
       ELSE UNCHANGED proj
  /\ UNCHANGED <<journal, intent, chain, phase, pend, resLive, crashes, ghosts>>

Shadow(s, t) ==                                        \* a shadow trim (C-3)
  /\ AtRest /\ ~Has(<<"SHADOW", s>>)
  /\ Put(Row("SHADOW", <<"SHADOW", s>>, t, 1, NoRes))
  /\ IF MUTANT = "shadow_credits"                                  \* fact 1 restored
       THEN proj' = [proj EXCEPT !.locked[t] = @ + 1]
       ELSE UNCHANGED proj
  /\ UNCHANGED <<intent, chain, phase, pend, resLive, crashes, ghosts>>

Crash ==                                               \* the book process dies; memory is lost
  /\ phase # "down" /\ crashes > 0
  /\ phase' = "down"
  /\ pend' = NoRow
  /\ resLive' = [r \in Res |-> FALSE]
  /\ crashes' = crashes - 1
  /\ crashedBehind' = (crashedBehind \/ (CatchingUp /\ proj.seq < Len(journal)))  \* inside catch_up
  /\ UNCHANGED <<journal, proj, intent, chain, replayNoop, openAtExit, recovered>>

-----------------------------------------------------------------------------
ProcStep ==
  \/ CycleStart \/ FinishCatchUp \/ ApplyProjection \/ PendingAppend \/ Exit
  \/ \E i \in Intents : CatchUpBook(i)
  \/ \E r \in Res : CatchUpRelease(r) \/ BuyReturn(r)
  \/ \E i \in Intents, t \in Tokens : IssueTrim(i, t)
  \/ \E r \in Res, t \in Tokens, a \in Amts : Reserve(r, t, a)

EnvStep ==
  \/ \E i \in Intents : Resolve(i) \/ Replay(i)
  \/ Get \/ Crash
  \/ \E s \in Shadows, t \in Tokens : Shadow(s, t)

Next == ProcStep \/ EnvStep

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Liveness. Fairness: model liveness (every intent is eventually terminal, as the
   model model's Live property gives), and the book process keeps running: cycles start,
   catch_up runs to its end, a buy call returns, the cycle exits. Crashes are finite. *)
Fairness ==
  /\ \A i \in Intents : WF_vars(Resolve(i)) /\ WF_vars(CatchUpBook(i))
  /\ \A r \in Res : WF_vars(CatchUpRelease(r)) /\ WF_vars(BuyReturn(r))
  /\ WF_vars(CycleStart) /\ WF_vars(FinishCatchUp) /\ WF_vars(Exit)
  /\ WF_vars(ApplyProjection) /\ WF_vars(PendingAppend)

LiveSpec == Spec /\ Fairness

HasDebitFor(r) == \E k \in 1..Len(journal) : journal[k].kind = "DEBIT" /\ journal[k].res = r

(* "... and eventually exists for every one" *)
CreditEventually ==
  \A i \in Intents : (intent[i].kind = "TRIM" /\ intent[i].st = "COMMITTED") ~> Has(<<"CREDIT", i>>)

ReservationCloses ==
  \A r \in Res : Has(<<"RESERVE", r>>) ~> (Has(<<"RELEASE", r>>) \/ HasDebitFor(r))

-----------------------------------------------------------------------------
(* Safety (section 4.5) *)

(* A CREDIT exists only for a COMMITTED PROFIT_TRIM fill, of that fill's USDC *)
CreditIffConfirmed ==
  \A k \in 1..Len(journal) : journal[k].kind = "CREDIT" =>
    LET i == journal[k].key[2] IN
      /\ intent[i].kind = "TRIM" /\ intent[i].st = "COMMITTED"
      /\ journal[k].tok = intent[i].tok /\ journal[k].amt = intent[i].fill

(* companion: a DEBIT exists only for a COMMITTED REDEPLOY_BUY fill, and closes its reservation *)
DebitOnlyConfirmed ==
  \A k \in 1..Len(journal) : journal[k].kind = "DEBIT" =>
    LET i == journal[k].key[2] IN
      /\ CommittedBuy(i) /\ journal[k].res = intent[i].res /\ journal[k].tok = intent[i].tok

OncePerKey == \A j, k \in 1..Len(journal) : j # k => journal[j].key # journal[k].key

(* At rest the projection is the fold of the journal up to book_seq. catch_up ends with
   book_seq at the last row by construction (FinishCatchUp writes View(Book, Len(journal))). *)
ProjectionIsFold ==
  AtRest => /\ proj.seq <= Len(journal)
            /\ proj = View(Fold(SubSeq(journal, 1, proj.seq)), proj.seq)

NoOverspend ==
  \A t \in Tokens : /\ Reserved(Book, t) <= Book.locked[t]
                    /\ proj.reserved[t] <= proj.locked[t]

(* Locked claims never exceed the chain's USDC, counting confirmed spends the book has not
   booked yet (between model COMMITTED and the next catch_up the chain has moved and
   the book has not). *)
PendingSpend == SumOver([i \in Intents |-> IF CommittedBuy(i) /\ ~Has(<<"DEBIT", i>>)
                                           THEN intent[i].fill ELSE 0], Intents)
Conserved == SumOver(Book.locked, Tokens) <= chain + PendingSpend

(* No GET step changes the journal or the projection *)
GetIsPure == [][Get => UNCHANGED <<journal, proj>>]_vars

(* No shadow step changes locked, in the journal's fold or in the projection *)
ShadowStep == Len(journal') = Len(journal) + 1 /\ journal'[Len(journal')].kind = "SHADOW"
ShadowInert == [][ShadowStep => /\ Fold(journal').locked = Fold(journal).locked
                                /\ proj'.locked = proj.locked]_vars

TypeOK ==
  /\ phase \in {"down", "start", "work", "exit"}
  /\ crashes \in 0..CrashBudget
  /\ proj.seq \in 0..Len(journal) + 1

-----------------------------------------------------------------------------
(* Witnesses: each is the negation of something that must be reachable *)

(* a fill still unknown at a cycle's exit catch_up, resolved later, then credited *)
W_late == ~(\E i \in Intents : openAtExit[i] /\ Has(<<"CREDIT", i>>))
(* a crash between a journal append and the projection write, then a correct catch_up *)
W_crash == ~recovered
(* a booked fact delivered again that changes nothing *)
W_replay == ~replayNoop
(* an aborted redeploy whose reservation is released *)
W_release == ~(\E i \in Intents : intent[i].kind = "BUY" /\ intent[i].st = "ABORTED"
                                  /\ Has(<<"RELEASE", intent[i].res>>))
(* sanity (non-vacuity): a redeploy buy debited at its fill, with a SHADOW row booked *)
W_debit == ~(/\ \E i \in Intents : CommittedBuy(i) /\ Has(<<"DEBIT", i>>)
             /\ Book.shadow > 0)

(* symmetry (safety cfgs only). TLC warns about a one-member set here; that warning is harmless. *)
Sym == Permutations(Tokens) \cup Permutations(Intents) \cup Permutations(Res)
       \cup Permutations(Shadows)
=============================================================================
