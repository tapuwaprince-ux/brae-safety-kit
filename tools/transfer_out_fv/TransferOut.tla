----------------------------- MODULE TransferOut -----------------------------
(***************************************************************************)
(* Model: USDC out to the sealed trusted wallet.             *)
(* formal specification (with 4.2 to 4.5).                *)
(*                                                                         *)
(* Two request slots on one chain (CHAIN = "base" or "solana") and one     *)
(* earlier COMMITTED reservation on the other chain (Prior), so the 24 h   *)
(* window is the shared Base + Solana ledger. Engine processes (Procs) run *)
(* request, confirm, the sender and the resolver; a second process acts    *)
(* concurrently. The environment changes the valuation state and tier at any     *)
(* step, raises KILL / leaves LIVE / breaks release identity (halt: one  *)
(* term, since every gate tests the three together),                      *)
(* deploys a new release sha, arms and disarms, registers a cash claim,    *)
(* passes the TTL, ages rows out of the window, crashes a process at any   *)
(* write boundary, times the signer out, and on the chain includes late,   *)
(* never, or lets another transaction consume the nonce (Base) / lets the  *)
(* last valid block height pass (Solana). Any principal (maker, agent,     *)
(* same-account human, forger, real checker) may attempt either phase.     *)
(*                                                                         *)
(* Amounts are abstract atoms (Amounts, ActLim, RollLim, Usdc0, Prior,     *)
(* ClaimAtoms): a tiny table with the ratified SHAPE (two tiers, per-action *)
(* below rolling, tier-down shrinks both). They are model units, not       *)
(* trading numbers; the real tables are tested in the R1 lane.             *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (section 4.8 mutant table) or      *)
(* "none".                                                                 *)
(*                                                                         *)
(* Action -> implementing function (refinement table):                    *)
(*   Reserve / Record   emergency_withdraw_policy.request: gates 1-6, one   *)
(*                      ledger lock spans window read, decision, PREPARED  *)
(*                      row; then the durable OPEN record                  *)
(*   Confirm            emergency_withdraw_policy.confirm: checker proof   *)
(*                      (withdraw_approval.verify), independent decode,    *)
(*                      every gate re-run on confirm-time data, refuse     *)
(*                      (never shrink); durable CONFIRMED record           *)
(*   RefuseTier         the same call refusing `limit` after a tier-down   *)
(*   Resume             the confirmed record handed (again) to the sender  *)
(*   Arm / ArmRefuse    usdc_transfer_out.send_confirmed: gate 9 (pipeline *)
(*                      lock, shut conditions, TTL last) then              *)
(*                      intent_lifecycle.arm (leg transfer; nonce or       *)
(*                      blockhash read here, never earlier)                *)
(*   SignB              Base: signer call (send_transaction signs + sends) *)
(*   SignS / WriteSigned / SendS                                           *)
(*                      Solana: cdp_sign_solana_tx, intent_lifecycle.signed*)
(*                      (signature + last valid height), broadcast         *)
(*   Resolve            intent_resolver + chain_readback (leg transfer):   *)
(*                      exact proof -> COMMITTED, dead -> ABORTED, else    *)
(*                      UNKNOWN (held); Solana unsigned -> NEVER_SENT      *)
(*   LedgerClose        reservation row follows the terminal record        *)
(*   Expire             TTL passed on OPEN/CONFIRMED -> EXPIRED            *)
(*   Reconcile          PREPARED row whose writer crashed before Record    *)
(*   Resend             mutant resend_on_unknown only                      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Requests, Procs, CHAIN, MUTANT, CrashBudget

ASSUME CHAIN \in {"base", "solana"}
ASSUME MUTANT \in {"none", "one_call_two_phase", "checker_is_agent", "resend_on_unknown",
                   "rolling_ignored", "unknown_releases", "limit_at_request_only",
                   "shrink_not_refuse", "destination_after_send", "stale_arm", "claims_ignored"}

(* ---- abstract amounts (model units) ---- *)
Amounts == {1, 2}
Tiers == {0, 1}
ActLim == [t \in Tiers |-> IF t = 0 THEN 1 ELSE 2]     \* per-action, after the outers
RollLim == [t \in Tiers |-> IF t = 0 THEN 2 ELSE 3]    \* rolling 24 h, after the outers
Usdc0 == 3        \* attested USDC on CHAIN before any transfer
Prior == 1        \* COMMITTED reservation on the other chain, inside the window
ClaimAtoms == 2   \* cash_claims.total(CHAIN) once a claim is registered

(* ---- principals: proof (key), kind, account, roles ---- *)
Principals == {"maker", "checker", "agent", "peer", "forger"}
KeyValid(c) == c # "forger"                          \* the forger's signature never verifies
Kind(c) == IF c = "agent" THEN "agent" ELSE "human"
Account(c) == IF c \in {"maker", "peer"} THEN "A" ELSE "B"
HasRole(c, role) == IF role = "maker" THEN c = "maker" ELSE TRUE   \* registry: every principal may hold checker
Maker == "maker"

MakerOK(c) == KeyValid(c) /\ HasRole(c, "maker")
CheckerOK(c) == /\ KeyValid(c) /\ HasRole(c, "checker")
                /\ c # Maker /\ Account(c) # Account(Maker)
                /\ (MUTANT = "checker_is_agent" \/ Kind(c) = "human")
(* the truth used by TwoActors, independent of the mutant *)
ValidChecker(c) == c \in Principals /\ KeyValid(c) /\ Kind(c) = "human"
                   /\ c # Maker /\ Account(c) # Account(Maker)

States == {"none", "OPEN", "CONFIRMED", "ARMED", "SIGNED", "UNKNOWN", "COMMITTED", "ABORTED", "EXPIRED"}
OpenSt == {"OPEN", "CONFIRMED", "ARMED", "SIGNED", "UNKNOWN"}
Closed == {"COMMITTED", "ABORTED", "EXPIRED"}
Dests == {"trusted", "evil"}
TxSt == {"none", "pending", "included", "consumed", "expired"}
Dead == {"consumed", "expired"}
PCs == {"idle", "res", "conf", "armed", "signed", "sig2"}

VARIABLES
  (* environment *)
  halt, arm, valState, claimOn, ttl, aged, priorAged, crashes,
  (* durable: request records (folded with the intent journal) and the reservation ledger *)
  st, amt, dest, confAmt, chkAmt, confirmBy, led,
  (* engine processes (memory: lost on crash) and the two locks *)
  pc, cur, lock, plock,
  (* chain *)
  tx,
  (* ghosts for the invariants and witnesses *)
  sends, booked, sawUnknown, badAction, badRoll, badClaims, badShut, refusedLate, tierRefused

envv == <<halt, arm, valState, claimOn, ttl, aged, priorAged, crashes>>
durv == <<st, amt, dest, confAmt, chkAmt, confirmBy, led>>
procv == <<pc, cur, lock, plock>>
ghostv == <<sends, booked, sawUnknown, badAction, badRoll, badClaims, badShut, refusedLate, tierRefused>>
vars == <<envv, durv, procv, tx, ghostv>>

Sym == Permutations(Requests) \cup Permutations(Procs)

-----------------------------------------------------------------------------
(* Sums, views and truths *)

RECURSIVE SumF(_, _)
SumF(S, f) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumF(S \ {x}, f)
Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

PriorW == IF priorAged THEN 0 ELSE Prior
Claims == IF claimOn THEN ClaimAtoms ELSE 0
(* attested USDC on CHAIN: what has really left is gone *)
Bal == Usdc0 - SumF({q \in Requests : tx[q] = "included"}, confAmt)
OtherPrep(r) == SumF({q \in Requests \ {r} : led[q] = "PREPARED"}, amt)

valFresh == valState # "STALE"
valTier == IF valState = "T1" THEN 1 ELSE 0
(* arm: "on" = armed under the running release sha; "stale" = armed under an older sha *)
ArmEffTruth == arm = "on"
ArmEff == arm = "on" \/ (MUTANT = "stale_arm" /\ arm = "stale")   \* stale_arm: sha not compared

(* the code's view (mutants change it) *)
FreeView(r) == IF MUTANT = "claims_ignored" THEN Bal ELSE Bal - Claims - OtherPrep(r)
ActView(r) == IF ~ArmEff \/ ~valFresh THEN 0 ELSE Min(ActLim[valTier], FreeView(r))
RollView == IF ~ArmEff \/ ~valFresh THEN 0 ELSE RollLim[valTier]
LedgerWin == PriorW + SumF({q \in Requests : led[q] \in {"PREPARED", "COMMITTED"} /\ ~aged[q]}, amt)
EnvOK == ~halt /\ ArmEff /\ valFresh                 \* gates 1-5 (environment part)
NoneOpen == \A q \in Requests : st[q] \notin OpenSt           \* gate 6 IN_FLIGHT

(* the truth (independent of the mutant) *)
ActTruth(r) == IF ~ArmEffTruth \/ ~valFresh THEN 0
               ELSE Min(ActLim[valTier], Bal - Claims - OtherPrep(r))
RollTruth == IF ~ArmEffTruth \/ ~valFresh THEN 0 ELSE RollLim[valTier]
(* what really counts against the window: the ledger's held rows, and any transfer
   the chain has taken or may still take whatever the ledger says *)
Held(q) == Max(IF led[q] \in {"PREPARED", "COMMITTED"} THEN amt[q] ELSE 0,
               IF tx[q] \in {"pending", "included"} THEN confAmt[q] ELSE 0)
TrueWin == PriorW + SumF({q \in Requests : ~aged[q]}, [q \in Requests |-> Held(q)])
ShutTruth(r) == halt \/ ~ArmEffTruth \/ ~valFresh \/ ttl[r]

Holding(r) == \E p \in Procs : pc[p] # "idle" /\ cur[p] = r
Bcast(r) == IF tx[r] = "none" THEN {"none", "pending"} ELSE {tx[r]}   \* a timeout may or may not reach the network

-----------------------------------------------------------------------------
Init ==
  /\ halt = FALSE /\ arm = "on" /\ valState = "T1" /\ claimOn = FALSE
  /\ ttl = [r \in Requests |-> FALSE] /\ aged = [r \in Requests |-> FALSE]
  /\ priorAged = FALSE /\ crashes = 0
  /\ st = [r \in Requests |-> "none"] /\ amt = [r \in Requests |-> 0]
  /\ dest = [r \in Requests |-> "none"] /\ confAmt = [r \in Requests |-> 0]
  /\ chkAmt = [r \in Requests |-> 0] /\ confirmBy = [r \in Requests |-> "none"]
  /\ led = [r \in Requests |-> "none"]
  /\ pc = [p \in Procs |-> "idle"] /\ cur = [p \in Procs |-> "none"]
  /\ lock = "none" /\ plock = "none"
  /\ tx = [r \in Requests |-> "none"]
  /\ sends = [r \in Requests |-> 0] /\ booked = [r \in Requests |-> 0]
  /\ sawUnknown = [r \in Requests |-> FALSE]
  /\ badAction = FALSE /\ badRoll = FALSE /\ badClaims = FALSE /\ badShut = FALSE
  /\ refusedLate = FALSE /\ tierRefused = FALSE

-----------------------------------------------------------------------------
(* Phase 1: request (maker's proof; gates 1-6; PREPARED, then the OPEN record) *)

Reserve(p, r, c, a, d) ==
  /\ pc[p] = "idle" /\ lock = "none" /\ st[r] = "none" /\ led[r] = "none"
  /\ MakerOK(c)                                   \* any other principal: `principals` / `proof`
  /\ EnvOK
  /\ a <= ActView(r)                              \* LIMITS_ZERO_WA2 / limit
  /\ NoneOpen                                     \* IN_FLIGHT
  /\ (MUTANT = "rolling_ignored" \/ LedgerWin + a <= RollView)     \* rolling
  /\ led' = [led EXCEPT ![r] = "PREPARED"]
  /\ amt' = [amt EXCEPT ![r] = a] /\ dest' = [dest EXCEPT ![r] = d]
  /\ lock' = p /\ pc' = [pc EXCEPT ![p] = "res"] /\ cur' = [cur EXCEPT ![p] = r]
  /\ badRoll' = (badRoll \/ TrueWin + a > RollTruth)
  /\ badClaims' = (badClaims \/ a > Bal - Claims)
  /\ UNCHANGED <<envv, st, confAmt, chkAmt, confirmBy, plock, tx,
                 sends, booked, sawUnknown, badAction, badShut, refusedLate, tierRefused>>

Record(p) ==
  LET r == cur[p] IN
  /\ pc[p] = "res"
  /\ IF MUTANT = "one_call_two_phase"
       THEN \* fact 4: both phases in one call, the checker is a caller string
            /\ st' = [st EXCEPT ![r] = "CONFIRMED"]
            /\ confirmBy' = [confirmBy EXCEPT ![r] = Maker]
            /\ confAmt' = [confAmt EXCEPT ![r] = amt[r]] /\ chkAmt' = [chkAmt EXCEPT ![r] = amt[r]]
            /\ pc' = [pc EXCEPT ![p] = "conf"] /\ cur' = cur
       ELSE /\ st' = [st EXCEPT ![r] = "OPEN"]
            /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = "none"]
            /\ UNCHANGED <<confirmBy, confAmt, chkAmt>>
  /\ lock' = "none"
  /\ UNCHANGED <<envv, amt, dest, led, plock, tx, ghostv>>

-----------------------------------------------------------------------------
(* Phase 2: confirm (a separate call; checker's proof; every gate re-run) *)

ConfirmGates(r, c, ra, rd) ==
  /\ st[r] = "OPEN" /\ CheckerOK(c)
  /\ ra = amt[r] /\ rd = dest[r]                  \* independent decode of the restated body
  /\ EnvOK /\ ~ttl[r]                             \* ttl_expired re-checked at confirm
  /\ (MUTANT = "rolling_ignored" \/ LedgerWin <= RollView)
  /\ (MUTANT = "destination_after_send" \/ dest[r] = "trusted")    \* destination / WALLET_HMAC

Confirm(p, r, c, ra, rd) ==
  /\ pc[p] = "idle"
  /\ ConfirmGates(r, c, ra, rd)
  /\ LET lim == ActView(r)
         ca == IF MUTANT = "limit_at_request_only" THEN amt[r]
               ELSE IF MUTANT = "shrink_not_refuse" /\ amt[r] > lim THEN lim
               ELSE amt[r]
     IN /\ IF MUTANT = "limit_at_request_only" THEN TRUE
           ELSE IF MUTANT = "shrink_not_refuse" THEN lim >= 1
           ELSE amt[r] <= lim                     \* refuse, never shrink
        /\ confAmt' = [confAmt EXCEPT ![r] = ca]
        /\ badAction' = (badAction \/ ca > ActTruth(r))
        /\ badClaims' = (badClaims \/ ca > Bal - Claims)
  /\ chkAmt' = [chkAmt EXCEPT ![r] = ra]
  /\ confirmBy' = [confirmBy EXCEPT ![r] = c]
  /\ st' = [st EXCEPT ![r] = "CONFIRMED"]
  /\ pc' = [pc EXCEPT ![p] = "conf"] /\ cur' = [cur EXCEPT ![p] = r]
  /\ badRoll' = (badRoll \/ TrueWin > RollTruth)
  /\ UNCHANGED <<envv, amt, dest, led, lock, plock, tx,
                 sends, booked, sawUnknown, badShut, refusedLate, tierRefused>>

(* the same call refusing `limit` because the tier went down between the phases *)
RefuseTier(p, r) ==
  /\ pc[p] = "idle" /\ ~tierRefused
  /\ MUTANT \notin {"limit_at_request_only", "shrink_not_refuse"}
  /\ ConfirmGates(r, "checker", amt[r], dest[r])
  /\ amt[r] > ActLim[valTier] /\ amt[r] <= FreeView(r)
  /\ tierRefused' = TRUE
  /\ UNCHANGED <<envv, durv, procv, tx, sends, booked, sawUnknown,
                 badAction, badRoll, badClaims, badShut, refusedLate>>

Resume(p, r) ==
  /\ pc[p] = "idle" /\ st[r] = "CONFIRMED" /\ ~Holding(r)
  /\ pc' = [pc EXCEPT ![p] = "conf"] /\ cur' = [cur EXCEPT ![p] = r]
  /\ UNCHANGED <<envv, durv, lock, plock, tx, ghostv>>

-----------------------------------------------------------------------------
(* Sender: gate 9 (the last gate) then arm, sign, send. No RPC before Arm. *)

LastGate(r) == plock = "none" /\ st[r] = "CONFIRMED" /\ ~halt /\ ArmEff /\ valFresh /\ ~ttl[r]

Arm(p) ==
  LET r == cur[p] IN
  /\ pc[p] = "conf" /\ LastGate(r)
  /\ st' = [st EXCEPT ![r] = "ARMED"]
  /\ plock' = p /\ pc' = [pc EXCEPT ![p] = "armed"]
  \* ShutMeansShut is decided here: after the last gate nothing is checked before the signer call
  /\ badShut' = (badShut \/ ShutTruth(r))
  /\ UNCHANGED <<envv, amt, dest, confAmt, chkAmt, confirmBy, led, cur, lock, tx,
                 sends, booked, sawUnknown, badAction, badRoll, badClaims, refusedLate, tierRefused>>

ArmRefuse(p) ==       \* CYCLE_RUNNING, kill, mode, release, TRANSFERS_NOT_ARMED, valuation, ttl_expired
  /\ pc[p] = "conf" /\ ~LastGate(cur[p])
  /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = "none"]
  /\ UNCHANGED <<envv, durv, lock, plock, tx, ghostv>>

LateDestRefusal(r) == MUTANT = "destination_after_send" /\ dest[r] # "trusted"   \* fact 8

SignB(p) ==           \* Base: the signer call signs and sends; a timeout may or may not broadcast
  LET r == cur[p] IN
  /\ CHAIN = "base" /\ pc[p] = "armed"
  /\ sends' = [sends EXCEPT ![r] = @ + 1]
  /\ \E v \in Bcast(r) : tx' = [tx EXCEPT ![r] = v]
  /\ refusedLate' = (refusedLate \/ LateDestRefusal(r))
  /\ plock' = "none" /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = "none"]
  /\ UNCHANGED <<envv, durv, lock, booked, sawUnknown, badAction, badRoll, badClaims, badShut, tierRefused>>

SignS(p) ==           \* Solana: the signer call signs only; on timeout nothing can be broadcast
  LET r == cur[p] IN
  /\ CHAIN = "solana" /\ pc[p] = "armed"
  /\ sends' = [sends EXCEPT ![r] = @ + 1]
  /\ \/ pc' = [pc EXCEPT ![p] = "signed"] /\ UNCHANGED <<cur, plock>>
     \/ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = "none"] /\ plock' = "none"
  /\ UNCHANGED <<envv, durv, lock, tx, booked, sawUnknown, badAction, badRoll, badClaims, badShut,
                 refusedLate, tierRefused>>

WriteSigned(p) ==
  LET r == cur[p] IN
  /\ pc[p] = "signed"
  /\ st' = [st EXCEPT ![r] = "SIGNED"]
  /\ pc' = [pc EXCEPT ![p] = "sig2"]
  /\ UNCHANGED <<envv, amt, dest, confAmt, chkAmt, confirmBy, led, cur, lock, plock, tx, ghostv>>

SendS(p) ==
  LET r == cur[p] IN
  /\ pc[p] = "sig2"
  /\ \E v \in Bcast(r) : tx' = [tx EXCEPT ![r] = v]
  /\ refusedLate' = (refusedLate \/ LateDestRefusal(r))
  /\ plock' = "none" /\ pc' = [pc EXCEPT ![p] = "idle"] /\ cur' = [cur EXCEPT ![p] = "none"]
  /\ UNCHANGED <<envv, durv, lock, sends, booked, sawUnknown, badAction, badRoll, badClaims, badShut,
                 tierRefused>>

(* mutant only: a second signer call after an unknown outcome *)
Resend(p, r) ==
  /\ MUTANT = "resend_on_unknown"
  /\ pc[p] = "idle" /\ plock = "none" /\ st[r] = "UNKNOWN"
  /\ sends' = [sends EXCEPT ![r] = @ + 1]
  /\ \E v \in Bcast(r) : tx' = [tx EXCEPT ![r] = v]
  /\ UNCHANGED <<envv, durv, procv, booked, sawUnknown, badAction, badRoll, badClaims, badShut,
                 refusedLate, tierRefused>>

-----------------------------------------------------------------------------
(* Resolver and closers (the cycle, holding the pipeline lock for one step) *)

Resolve(p, r) ==
  /\ pc[p] = "idle" /\ plock = "none" /\ st[r] \in {"ARMED", "SIGNED", "UNKNOWN"}
  /\ IF CHAIN = "solana" /\ st[r] = "ARMED"
       THEN st' = [st EXCEPT ![r] = "ABORTED"] /\ sawUnknown' = sawUnknown     \* NEVER_SENT
     ELSE IF tx[r] = "included"
       THEN st' = [st EXCEPT ![r] = "COMMITTED"] /\ sawUnknown' = sawUnknown   \* exact transfer proof
     ELSE IF tx[r] \in Dead
       THEN st' = [st EXCEPT ![r] = "ABORTED"] /\ sawUnknown' = sawUnknown     \* CONSUMED / expired
     ELSE IF MUTANT = "unknown_releases"
       THEN st' = [st EXCEPT ![r] = "ABORTED"] /\ sawUnknown' = [sawUnknown EXCEPT ![r] = TRUE]
     ELSE /\ st[r] # "UNKNOWN"
          /\ st' = [st EXCEPT ![r] = "UNKNOWN"] /\ sawUnknown' = [sawUnknown EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<envv, amt, dest, confAmt, chkAmt, confirmBy, led, procv, tx,
                 sends, booked, badAction, badRoll, badClaims, badShut, refusedLate, tierRefused>>

LedgerClose(p, r) ==
  /\ pc[p] = "idle" /\ lock = "none" /\ st[r] \in Closed /\ led[r] = "PREPARED"
  /\ led' = [led EXCEPT ![r] = IF st[r] = "COMMITTED" THEN "COMMITTED" ELSE "ABORTED"]
  /\ booked' = [booked EXCEPT ![r] = IF st[r] = "COMMITTED" THEN @ + 1 ELSE @]
  /\ ttl' = [ttl EXCEPT ![r] = FALSE]          \* (state compression: TTL means nothing once closed)
  /\ UNCHANGED <<halt, arm, valState, claimOn, aged, priorAged, crashes, st, amt, dest, confAmt, chkAmt, confirmBy, procv, tx,
                 sends, sawUnknown, badAction, badRoll, badClaims, badShut, refusedLate, tierRefused>>

Expire(p, r) ==
  /\ pc[p] = "idle" /\ st[r] \in {"OPEN", "CONFIRMED"} /\ ttl[r]
  /\ st' = [st EXCEPT ![r] = "EXPIRED"]
  /\ UNCHANGED <<envv, amt, dest, confAmt, chkAmt, confirmBy, led, procv, tx, ghostv>>

Reconcile(p, r) ==
  /\ pc[p] = "idle" /\ lock = "none" /\ st[r] = "none" /\ led[r] = "PREPARED"
  /\ led' = [led EXCEPT ![r] = "ABORTED"]
  /\ UNCHANGED <<envv, st, amt, dest, confAmt, chkAmt, confirmBy, procv, tx, ghostv>>

-----------------------------------------------------------------------------
(* Environment *)

Halt ==           \* KILL appears, execution mode leaves LIVE, or release identity fails
  /\ ~halt
  /\ halt' = TRUE
  /\ UNCHANGED <<arm, valState, claimOn, ttl, aged, priorAged, crashes, durv, procv, tx, ghostv>>
Deploy ==         \* a deploy changes the release sha: an arm made under the old sha goes stale
  /\ arm = "on"
  /\ arm' = "stale"
  /\ UNCHANGED <<halt, valState, claimOn, ttl, aged, priorAged, crashes, durv, procv, tx, ghostv>>
ArmOn ==          \* owner arms `transfers` under the running release sha
  /\ arm # "on"
  /\ arm' = "on"
  /\ UNCHANGED <<halt, valState, claimOn, ttl, aged, priorAged, crashes, durv, procv, tx, ghostv>>
Disarm ==
  /\ arm # "off"
  /\ arm' = "off"
  /\ UNCHANGED <<halt, valState, claimOn, ttl, aged, priorAged, crashes, durv, procv, tx, ghostv>>
ValUpdate ==            \* valuation state and tier change at any step (a non-FRESH sample forgets the tier)
  /\ \E n \in {"T1", "T0", "STALE"} \ {valState} : valState' = n
  /\ UNCHANGED <<halt, arm, claimOn, ttl, aged, priorAged, crashes, durv, procv, tx, ghostv>>
Claim ==          \* a cash claim (locked profit, gas reserve) is registered on CHAIN
  /\ ~claimOn
  /\ claimOn' = TRUE
  /\ UNCHANGED <<halt, arm, valState, ttl, aged, priorAged, crashes, durv, procv, tx, ghostv>>
Tick(r) ==        \* time passes the request's TTL
  /\ ~ttl[r]
  /\ st[r] \in {"OPEN", "CONFIRMED"}    \* after the last gate the TTL is never read again
  /\ ttl' = [ttl EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<halt, arm, valState, claimOn, aged, priorAged, crashes,
                 durv, procv, tx, ghostv>>
Age(r) ==         \* a COMMITTED row leaves the 24 h window
  /\ ~aged[r]
  /\ led[r] = "COMMITTED"
  /\ aged' = [aged EXCEPT ![r] = TRUE]
  /\ UNCHANGED <<halt, arm, valState, claimOn, ttl, priorAged, crashes,
                 durv, procv, tx, ghostv>>
AgePrior ==
  /\ ~priorAged
  /\ priorAged' = TRUE
  /\ UNCHANGED <<halt, arm, valState, claimOn, ttl, aged, crashes,
                 durv, procv, tx, ghostv>>
Crash(p) ==       \* a crash between any two steps of p: a crash at every write boundary
  /\ pc[p] # "idle"
  /\ crashes < CrashBudget
  /\ crashes' = crashes + 1
  /\ pc' = [pc EXCEPT ![p] = "idle"]
  /\ cur' = [cur EXCEPT ![p] = "none"]
  /\ lock' = IF lock = p THEN "none" ELSE lock
  /\ plock' = IF plock = p THEN "none" ELSE plock
  /\ UNCHANGED <<halt, arm, valState, claimOn, ttl, aged, priorAged,
                 durv, tx, ghostv>>

(* chain *)
SetTx(r, v) == tx' = [tx EXCEPT ![r] = v] /\ UNCHANGED <<envv, durv, procv, ghostv>>
Include(r) ==     \* now, or late (after the resolver said UNKNOWN); "never" is not taking it
  /\ tx[r] = "pending"
  /\ SetTx(r, "included")
Consume(r) ==     \* Base: another transaction takes the nonce
  /\ CHAIN = "base"
  /\ st[r] \in {"ARMED", "UNKNOWN"}
  /\ tx[r] \in {"none", "pending"}
  /\ SetTx(r, "consumed")
ExpireTx(r) ==    \* Solana: the last valid block height passes
  /\ CHAIN = "solana"
  /\ st[r] \in {"SIGNED", "UNKNOWN"}
  /\ tx[r] \in {"none", "pending"}
  /\ SetTx(r, "expired")

Env == Halt \/ Deploy \/ ArmOn \/ Disarm \/ ValUpdate \/ Claim \/ AgePrior
       \/ \E r \in Requests : Tick(r) \/ Age(r) \/ Include(r) \/ Consume(r) \/ ExpireTx(r)
       \/ \E p \in Procs : Crash(p)

ProcStep(p) ==
  \/ \E r \in Requests, c \in Principals, a \in Amounts, d \in Dests : Reserve(p, r, c, a, d)
  \/ Record(p)
  \/ \E r \in Requests, c \in Principals, ra \in Amounts, rd \in Dests : Confirm(p, r, c, ra, rd)
  \/ \E r \in Requests : RefuseTier(p, r) \/ Resume(p, r) \/ Resend(p, r)
  \/ Arm(p) \/ ArmRefuse(p) \/ SignB(p) \/ SignS(p) \/ WriteSigned(p) \/ SendS(p)
  \/ \E r \in Requests : Resolve(p, r) \/ LedgerClose(p, r) \/ Expire(p, r) \/ Reconcile(p, r)

Next == Env \/ \E p \in Procs : ProcStep(p)

Spec == Init /\ [][Next]_vars

(* Liveness: model assumptions. Process steps and the closers are fair; the TTL passes;
   a pending or stuck transfer is eventually decided by the chain (included, nonce consumed by
   some transaction, or last valid height passed: the NonceFill assumption, O-1/O-2).
   Environment moves (valuation, KILL, arm, deploy, claims, crashes) get no fairness. *)
Closer(r) == \E p \in Procs : Resolve(p, r) \/ LedgerClose(p, r) \/ Expire(p, r) \/ Reconcile(p, r)
Decide(r) == Include(r) \/ Consume(r) \/ ExpireTx(r)
SenderStep(p) == Record(p) \/ Arm(p) \/ ArmRefuse(p) \/ SignB(p) \/ SignS(p) \/ WriteSigned(p) \/ SendS(p)
Fairness == /\ \A p \in Procs : WF_vars(SenderStep(p))
            /\ \A r \in Requests : SF_vars(Closer(r)) /\ WF_vars(Tick(r)) /\ SF_vars(Decide(r))
LiveSpec == Spec /\ Fairness

-----------------------------------------------------------------------------
(* Safety (section 4.8) *)

TypeOK ==
  /\ halt \in BOOLEAN /\ arm \in {"on", "off", "stale"} /\ valState \in {"T1", "T0", "STALE"}
  /\ st \in [Requests -> States] /\ led \in [Requests -> {"none", "PREPARED", "COMMITTED", "ABORTED"}]
  /\ tx \in [Requests -> TxSt] /\ pc \in [Procs -> PCs]
  /\ lock \in Procs \cup {"none"} /\ plock \in Procs \cup {"none"}

TwoActors == \A r \in Requests : sends[r] > 0 => ValidChecker(confirmBy[r])
AtMostOneSend == \A r \in Requests : sends[r] <= 1
WithinAction == ~badAction
WithinRolling == ~badRoll
DestinationSealed == \A r \in Requests : sends[r] > 0 => dest[r] = "trusted"
ExactAmount == \A r \in Requests : sends[r] > 0 => confAmt[r] = amt[r] /\ chkAmt[r] = amt[r]
ShutMeansShut == ~badShut
RefuseBeforeChain == ~refusedLate
UnknownHolds == \A r \in Requests : tx[r] = "pending" =>
                  /\ led[r] = "PREPARED"
                  /\ \A q \in Requests \ {r} : st[q] \notin OpenSt
ClaimsRespected == ~badClaims
(* helper (not in the section 4.8 list): a COMMITTED transfer is booked exactly once *)
BookOnce == \A r \in Requests : booked[r] <= 1 /\ (booked[r] = 1 <=> led[r] = "COMMITTED")

(* Liveness *)
ReservationCloses == \A r \in Requests : led[r] = "PREPARED" ~> led[r] \in {"COMMITTED", "ABORTED"}

-----------------------------------------------------------------------------
(* Witnesses: each W_<name> is the negation of a condition that must be reachable;
   TLC must report it violated. *)

W_committed == ~\E r \in Requests : st[r] = "COMMITTED" /\ led[r] = "COMMITTED" /\ sends[r] = 1
                                     /\ booked[r] = 1
W_tier_down == ~tierRefused
W_unknown_booked == ~\E r \in Requests : sawUnknown[r] /\ st[r] = "COMMITTED" /\ led[r] = "COMMITTED"
                                          /\ booked[r] = 1
W_consumed == ~\E r \in Requests : sawUnknown[r] /\ tx[r] = "consumed" /\ st[r] = "ABORTED"
                                    /\ led[r] = "ABORTED"
W_expiry == ~\E r \in Requests : st[r] = "EXPIRED" /\ led[r] = "ABORTED"
=============================================================================
