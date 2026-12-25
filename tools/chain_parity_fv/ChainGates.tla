----------------------------- MODULE ChainGates -----------------------------
(***************************************************************************)
(* Model shared chain gates, formal specification*)
(*                                                                         *)
(* One intent per chain in Chains. Each walks 4.7's order: gates 1-9, the  *)
(* approval leg (chains in HAS_APPROVAL only), gates 10-13 on the built    *)
(* swap, the swap leg. A refusal after a confirmed approval arms approve0  *)
(* and the intent stays open until it confirms.                            *)
(*                                                                         *)
(* Environment: any side; any fact unread at its gate; a quote goes stale; *)
(* the attested view, endpoint health and policy validity are chosen at Init   *)
(* and each may flip between any two steps (FlipBudget); an isolation     *)
(* flag appears (gate 1 refusal); KILL appears; the paid endpoints fail   *)
(* one at a time or together; the approval confirms, reverts or stays     *)
(* unknown (armed); a crash at any step before the swap is armed (gates   *)
(* re-run, legs are durable); a rebuild before arm (re-quote from gate 6).*)
(*                                                                         *)
(* Values are abstract: requested amount Req = 2, attested qty in 0..2,    *)
(* fee in 1..2 against Ceil = 1, tolerance in 1..2 with the SELL fallback  *)
(* Fallback = 1 (least-risk end).                                          *)
(*                                                                         *)
(* MUTANT selects one deliberate defect from the 4.10 table, or "none".    *)
(* A chain-specific mutant applies only on the chain whose fact it         *)
(* restores (MC below).                                                    *)
(*                                                                         *)
(* Action -> implementing function:                                        *)
(*   GateStep        chain_gates.run (one gate of GATES per step)          *)
(*   (facts)         chain_facts.gather / BaseFacts / SolanaFacts          *)
(*   Avail, Flags    rpc_roles.endpoints(chain, "sign_read") (suite)     *)
(*   ApprovalStep    executor approval leg, after gates 1-9 (V1)           *)
(*   ArmSwap/ArmA0   intent_lifecycle.arm (model; approve0 leg, V2)     *)
(*   fee check       fee_ceiling (4.5)                                     *)
(*                                                                         *)
(* Enforced is the set of gate ids that may stop an intent     *)
(* (chain_parity.ENFORCED, plus the gates the native code already          *)
(* enforces), the same for every chain in a configuration. A refusal at a  *)
(* gate outside it is shadow: recorded (would) and the intent goes on.     *)
(* The configurations of model run with Enforced <- AllGates (every    *)
(* gate enforces, exactly as before). Exit paths: chain_parity enforces    *)
(* nothing on an exit; in the model ExitNotBlockedByView and its mutant    *)
(* exit_waits_for_view already cover the view (spec F2: words only).       *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS Chains, HAS_APPROVAL, MUTANT, CrashBudget, RebuildBudget, KillBudget, FlipBudget, Enforced

ASSUME Chains \subseteq {"base", "solana"} /\ Chains # {}
ASSUME HAS_APPROVAL \subseteq Chains
ASSUME FlipBudget \in Nat

ORDER == <<"chain_open", "view_fresh", "asset_known", "balance", "gas_native",
           "quote_present", "impact", "quote_vs_mark", "slippage",
           "no_loss", "fee_ceiling", "bound_in_bytes", "preflight">>
NG == Len(ORDER)
PRE == 9
Group1 == {ORDER[i] : i \in 1..PRE}
AllGates == {ORDER[i] : i \in 1..NG}
Pos(g) == CHOOSE i \in 1..NG : ORDER[i] = g
Early(g) == Pos(g) < 6          \* a rebuild re-runs from gate 6 (quote_present)
Range(sq) == {sq[i] : i \in DOMAIN sq}
Min(a, b) == IF a <= b THEN a ELSE b

Req == 2
Ceil == 1
Fallback == 1
Paid == {"p1", "p2"}
Endpoints == {"p1", "p2", "pub"}
BuyOnlyCodes == {"INSUFFICIENT_USDC", "USDC_UNREAD", "POLICY_UNREAD"}
Terminal == {"done", "refused", "aborted", "failed"}

MC(m) == CASE m = "solana_skips_balance"       -> {"solana"}
           [] m = "base_skips_impact"        -> {"base"}
           [] m = "unparsable_impact_passes" -> {"solana"}
           [] m = "unread_as_zero"           -> {"solana"}
           [] m = "approve_before_gates"     -> {"base"}
           [] m = "no_revoke_on_refusal"     -> {"base"}
           [] m = "retry_widens_sell"        -> {"base"}
           [] m = "fee_from_quote_dict"      -> {"solana"}
           [] m = "no_fee_ceiling"           -> {"base"}
           [] m = "public_in_sign_role"      -> {"base"}
           [] m = "enforce_differs_by_chain" -> {"solana"}
           [] OTHER                          -> {"base", "solana"}
Mut(m, c) == MUTANT = m /\ c \in MC(m)

ASSUME Enforced \subseteq AllGates

\* The enforced set chain c runs with. Mutant enforce_differs_by_chain: Solana enforces balance, Base does not.
EnfOf(c) == IF Mut("enforce_differs_by_chain", c) THEN Enforced \cup {"balance"}
            ELSE IF MUTANT = "enforce_differs_by_chain" THEN Enforced \ {"balance"}
            ELSE Enforced

VARIABLES s, gh, view, up, pol, kill, budget
vars == <<s, gh, view, up, pol, kill, budget>>
env == <<view, up, pol, kill>>

Rec0 == [st |-> "idle", side |-> "none", ex |-> FALSE, gi |-> 1, done |-> <<>>,
         qty |-> 0, amt |-> 0, tol |-> 0, tolFirst |-> 0,
         appr |-> "none", aAmt |-> 0, allow |-> 0, swap |-> "none", a0 |-> "none",
         code |-> "none", armedA |-> FALSE, armA |-> {}, aFee |-> 0,
         armedS |-> FALSE, armS |-> <<>>, sFee |-> 0, sBound |-> TRUE,
         polBad |-> FALSE, staleExit |-> FALSE, capped |-> FALSE, rg |-> "none"]
NG0 == [u |-> FALSE, pub |-> FALSE, fo |-> FALSE]

Init == /\ s = [c \in Chains |-> Rec0]
        /\ gh = NG0
        /\ view \in {"FRESH", "STALE"}
        /\ up \in [Endpoints -> BOOLEAN]
        /\ pol \in BOOLEAN
        /\ kill = FALSE
        /\ budget = [crash |-> 0, rebuild |-> 0, kill |-> 0, flip |-> 0]

-----------------------------------------------------------------------------
(* Gate helpers. r is the chain's record; every helper returns a record.  *)

AfterGate(c, r) == IF r.gi = PRE + 1 THEN (IF c \in HAS_APPROVAL THEN "appr" ELSE "built")
                   ELSE IF r.gi = NG + 1 THEN "ready" ELSE r.st
Adv(c, r) == LET r1 == [r EXCEPT !.done = Append(@, ORDER[r.gi]), !.gi = @ + 1]
             IN [r1 EXCEPT !.st = AfterGate(c, r1)]
SkipG(c, r) == LET r1 == [r EXCEPT !.gi = @ + 1] IN [r1 EXCEPT !.st = AfterGate(c, r1)]
RefSt(c, r) == IF r.allow > 0 \/ r.appr = "armed"
               THEN (IF Mut("no_revoke_on_refusal", c) THEN "refused" ELSE "revoking")
               ELSE "refused"
RefRaw(c, r, cd) == [r EXCEPT !.done = Append(@, ORDER[r.gi]), !.code = cd, !.st = RefSt(c, r), !.rg = ORDER[r.gi]]
\* a gate outside the chain's enforced set records would_refuse (chain_parity's ledger row; not
\* modelled, so a shadow refusal and a pass are one state) and the intent goes on.
\* Mutant shadow_refuses: a gate outside the set stops the intent anyway.
RefG(c, r, cd) == IF ORDER[r.gi] \in EnfOf(c) \/ Mut("shadow_refuses", c) THEN RefRaw(c, r, cd)
                  ELSE Adv(c, r)

O(rr) == {<<rr, NG0>>}
OU(rr) == {<<rr, [NG0 EXCEPT !.u = TRUE]>>}

SignRole(c) == IF Mut("public_in_sign_role", c) THEN Endpoints ELSE Paid
Avail(c) == {e \in SignRole(c) : up[e]}
Flags(e) == [u |-> FALSE, pub |-> e \notin Paid, fo |-> e = "p2" /\ ~up["p1"]]

SellTol(c, r, v) ==
  LET nt == IF r.tolFirst = 0 \/ Mut("retry_widens_sell", c) THEN v ELSE Min(v, r.tolFirst)
  IN [r EXCEPT !.tol = nt, !.tolFirst = IF @ = 0 THEN nt ELSE @]

PolBuy(r) == ~pol /\ r.side = "BUY"           \* an unresolved cell refuses a BUY
WithSeed(r) == [r EXCEPT !.polBad = @ \/ ~pol] \* ... and takes the pinned seed for a SELL

Outcomes(c, r) ==
  LET g == ORDER[r.gi] IN
  CASE g = "chain_open" ->
         O(Adv(c, r)) \cup O(RefG(c, r, "CHAIN_ISOLATED")) \cup O(RefG(c, r, "ISOLATION_UNREAD"))
    [] g = "view_fresh" ->
         IF r.ex /\ ~Mut("exit_waits_for_view", c) THEN O(Adv(c, r))
         ELSE IF view = "FRESH" THEN O(Adv(c, r)) ELSE O(RefG(c, r, "VIEW_NOT_FRESH"))
    [] g = "asset_known" ->
         LET strict == r.ex /\ view # "FRESH"
             vals == IF r.side = "SELL" THEN {0, 1, 2} ELSE {0}
             bad == O(RefG(c, r, "ASSET_UNATTESTED")) \cup O(RefG(c, r, "DECIMALS_MISMATCH"))
         IN IF strict
            THEN bad \cup {<<Adv(c, [r EXCEPT !.qty = q, !.staleExit = TRUE]), Flags(e)>> : q \in vals, e \in Avail(c)}
            ELSE bad \cup {<<Adv(c, [r EXCEPT !.qty = q]), NG0>> : q \in vals}
    [] g = "balance" ->
         IF r.side = "BUY"
         THEN O(Adv(c, [r EXCEPT !.amt = Req])) \cup O(RefG(c, r, "INSUFFICIENT_USDC"))
              \cup O(RefG(c, r, "USDC_UNREAD")) \cup O(RefG(c, r, "AMOUNT_UNREAD"))
         ELSE IF Mut("solana_skips_balance", c) THEN O(SkipG(c, [r EXCEPT !.amt = Req]))
         ELSE (IF Mut("buy_fact_blocks_sell", c)
               THEN O(RefG(c, r, "INSUFFICIENT_USDC")) \cup O(RefG(c, r, "USDC_UNREAD")) ELSE {})
              \cup (IF r.qty = 0 THEN O(RefG(c, r, "NOTHING_TO_SELL"))
                    ELSE O(Adv(c, [r EXCEPT !.amt = Min(Req, r.qty), !.capped = r.qty < Req])))
              \cup O(RefG(c, r, "AMOUNT_UNREAD"))
    [] g = "gas_native" ->
         O(Adv(c, r)) \cup O(RefG(c, r, "GAS_LOW"))
         \cup (IF Mut("unread_as_zero", c) THEN OU(RefG(c, r, "GAS_LOW")) ELSE O(RefG(c, r, "GAS_UNREAD")))
    [] g = "quote_present" ->
         O(Adv(c, r)) \cup O(RefG(c, r, "QUOTE_STALE")) \cup O(RefG(c, r, "QUOTE_UNREAD"))
    [] g = "impact" ->
         IF Mut("base_skips_impact", c) THEN O(SkipG(c, r))
         ELSE (IF Mut("unparsable_impact_passes", c) THEN OU(Adv(c, WithSeed(r)))
               ELSE O(RefG(c, r, "IMPACT_UNKNOWN")))
              \cup (IF PolBuy(r) THEN O(RefG(c, r, "POLICY_UNREAD"))
                    ELSE O(Adv(c, WithSeed(r))) \cup O(RefG(c, r, "IMPACT_HIGH")))
    [] g = "quote_vs_mark" ->
         IF r.ex THEN O(Adv(c, r))
         ELSE O(RefG(c, r, "MARK_UNKNOWN"))
              \cup (IF PolBuy(r) THEN O(RefG(c, r, "POLICY_UNREAD"))
                    ELSE O(Adv(c, WithSeed(r))) \cup O(RefG(c, r, "QUOTE_OFF_MARK")))
    [] g = "slippage" ->
         IF r.side = "BUY"
         THEN O(RefG(c, r, "SLIPPAGE_UNKNOWN"))
              \cup {<<Adv(c, [r EXCEPT !.tol = p, !.tolFirst = IF @ = 0 THEN p ELSE @]), NG0>> : p \in {1, 2}}
         ELSE {<<Adv(c, SellTol(c, r, IF p = 0 THEN Fallback ELSE p)), NG0>> : p \in {0, 1, 2}}
    [] g = "no_loss" ->
         IF r.side = "SELL" /\ ~r.ex
         THEN O(Adv(c, r)) \cup O(RefG(c, r, "STAGEB_FLOOR")) \cup O(RefG(c, r, "NOLOSS_UNREAD"))
         ELSE O(Adv(c, r))
    [] g = "fee_ceiling" ->
         IF r.ex THEN O(Adv(c, [r EXCEPT !.sFee = 0]))
         ELSE IF Mut("fee_from_quote_dict", c)
              THEN {<<Adv(c, [r EXCEPT !.sFee = f]), NG0>> : f \in {1, 2}}
         ELSE O(RefG(c, r, "FEE_UNKNOWN"))
              \cup (IF PolBuy(r) THEN O(RefG(c, r, "POLICY_UNREAD"))
                    ELSE {<<IF f > Ceil /\ ~Mut("no_fee_ceiling", c)
                            THEN RefG(c, r, "FEE_ABOVE_CEILING")
                            ELSE Adv(c, [WithSeed(r) EXCEPT !.sFee = f]), NG0>> : f \in {1, 2}})
    [] g = "bound_in_bytes" ->
         O(Adv(c, [r EXCEPT !.sBound = TRUE])) \cup O(RefG(c, r, "TARGET_NOT_PINNED"))
         \cup (IF Mut("minout_unbound", c) THEN O(Adv(c, [r EXCEPT !.sBound = FALSE]))
               ELSE O(RefG(c, r, "MINOUT_NOT_BOUND")))
    [] g = "preflight" ->
         O(RefG(c, r, "PREFLIGHT_UNREAD"))
         \cup UNION {{<<Adv(c, r), Flags(e)>>, <<RefG(c, r, "PREFLIGHT_FAILED"), Flags(e)>>} : e \in Avail(c)}

-----------------------------------------------------------------------------
(* Process actions *)

Start(c) == /\ s[c].st = "idle"
            /\ \E sd \in {"BUY", "SELL"}, x \in BOOLEAN :
                 /\ (x => sd = "SELL")
                 /\ s' = [s EXCEPT ![c].st = "gates", ![c].side = sd, ![c].ex = x]
            /\ UNCHANGED <<gh, env, budget>>

\* mutant approve_before_gates (fact 8): the approval is armed before gate 1
EarlyApprove(c) == /\ Mut("approve_before_gates", c)
                   /\ s[c].st = "gates" /\ s[c].gi = 1 /\ s[c].appr = "none" /\ ~kill
                   /\ s' = [s EXCEPT ![c].appr = "armed", ![c].aAmt = Req, ![c].armedA = TRUE,
                                     ![c].armA = Range(s[c].done), ![c].aFee = 1]
                   /\ UNCHANGED <<gh, env, budget>>

GateStep(c) == LET r == s[c] IN
  /\ \/ r.st = "gates" /\ r.gi <= PRE
     \/ r.st = "built" /\ r.gi > PRE /\ r.gi <= NG
  /\ \E o \in Outcomes(c, r) :
       /\ s' = [s EXCEPT ![c] = o[1]]
       /\ gh' = [u |-> gh.u \/ o[2].u, pub |-> gh.pub \/ o[2].pub, fo |-> gh.fo \/ o[2].fo]
  /\ UNCHANGED <<env, budget>>

ApprovalStep(c) == LET r == s[c] IN
  /\ r.st = "appr"
  /\ \/ /\ r.allow > 0 /\ r.allow = r.amt                \* exact allowance already in place
        /\ s' = [s EXCEPT ![c].st = "built"]
     \/ /\ r.allow > 0 /\ r.allow # r.amt                \* not exact (crash re-read a new cap)
        /\ s' = [s EXCEPT ![c].code = "APPROVAL_MISMATCH", ![c].st = RefSt(c, r)]
     \/ /\ r.allow = 0 /\ r.appr \in {"none", "reverted"} /\ ~kill
        /\ \E f \in {1, 2} :
             IF f > Ceil /\ ~r.ex /\ ~Mut("no_fee_ceiling", c)
             THEN s' = [s EXCEPT ![c].code = "FEE_ABOVE_CEILING", ![c].st = "refused"]
             ELSE s' = [s EXCEPT ![c].appr = "armed", ![c].aAmt = r.amt, ![c].armedA = TRUE,
                                 ![c].armA = Range(r.done), ![c].aFee = f]
  /\ UNCHANGED <<gh, env, budget>>

ArmSwap(c) == LET r == s[c] IN
  /\ r.st = "ready" /\ ~kill
  /\ c \in HAS_APPROVAL => r.allow = r.amt
  /\ s' = [s EXCEPT ![c].swap = "armed", ![c].st = "armed", ![c].armedS = TRUE, ![c].armS = r.done]
  /\ UNCHANGED <<gh, env, budget>>

ArmA0(c) == LET r == s[c] IN
  /\ r.st = "revoking" /\ r.allow > 0 /\ r.appr # "armed" /\ r.a0 = "none" /\ ~kill
  /\ s' = [s EXCEPT ![c].a0 = "armed"]
  /\ UNCHANGED <<gh, env, budget>>

Settle(c) == LET r == s[c] IN
  /\ r.st = "revoking" /\ r.allow = 0 /\ r.appr # "armed" /\ r.a0 # "armed"
  /\ s' = [s EXCEPT ![c].st = "aborted"]
  /\ UNCHANGED <<gh, env, budget>>

Proc(c) == Start(c) \/ EarlyApprove(c) \/ GateStep(c) \/ ApprovalStep(c) \/ ArmSwap(c) \/ ArmA0(c) \/ Settle(c)

(* Legs resolve on chain (model owns how the verdict is reached) *)

ResolveA(c) == LET r == s[c] IN
  /\ r.appr = "armed"
  /\ \/ s' = [s EXCEPT ![c].appr = "confirmed", ![c].allow = r.aAmt]   \* ApprovalStep then checks it is exact
     \/ s' = [s EXCEPT ![c].appr = "reverted",
                       ![c].code = IF r.st = "appr" THEN "APPROVAL_FAILED" ELSE r.code,
                       ![c].st = IF r.st = "appr" THEN "failed" ELSE r.st]
  /\ UNCHANGED <<gh, env, budget>>

ResolveS(c) == LET r == s[c] IN
  /\ r.swap = "armed"
  /\ \/ s' = [s EXCEPT ![c].swap = "confirmed", ![c].allow = r.allow - Min(r.allow, r.amt), ![c].st = "done"]
     \/ s' = [s EXCEPT ![c].swap = "reverted", ![c].code = "SWAP_REVERTED",
                       ![c].st = IF r.allow > 0
                                 THEN (IF Mut("no_revoke_on_refusal", c) THEN "refused" ELSE "revoking")
                                 ELSE "aborted"]
  /\ UNCHANGED <<gh, env, budget>>

ResolveA0(c) == /\ s[c].a0 = "armed"
                /\ s' = [s EXCEPT ![c].a0 = "confirmed", ![c].allow = 0, ![c].st = "aborted"]
                /\ UNCHANGED <<gh, env, budget>>

(* Environment *)

Crash(c) == /\ budget.crash < CrashBudget
            /\ s[c].st \in {"gates", "appr", "built", "ready"}
            /\ s' = [s EXCEPT ![c].st = "gates", ![c].gi = 1, ![c].done = <<>>]
            /\ budget' = [budget EXCEPT !.crash = @ + 1]
            /\ UNCHANGED <<gh, env>>

Rebuild(c) == /\ budget.rebuild < RebuildBudget
              /\ s[c].st \in {"built", "ready"}
              /\ s' = [s EXCEPT ![c].st = "gates", ![c].gi = 6, ![c].done = SelectSeq(s[c].done, Early)]
              /\ budget' = [budget EXCEPT !.rebuild = @ + 1]
              /\ UNCHANGED <<gh, env>>

Kill == /\ budget.kill < KillBudget /\ ~kill
        /\ kill' = TRUE /\ budget' = [budget EXCEPT !.kill = @ + 1]
        /\ UNCHANGED <<s, gh, view, up, pol>>

Flip == /\ budget.flip < FlipBudget
        /\ \/ (view' = (IF view = "FRESH" THEN "STALE" ELSE "FRESH")) /\ UNCHANGED <<up, pol>>
           \/ (\E e \in Endpoints : up' = [up EXCEPT ![e] = ~@]) /\ UNCHANGED <<view, pol>>
           \/ (pol' = ~pol) /\ UNCHANGED <<view, up>>
        /\ budget' = [budget EXCEPT !.flip = @ + 1]
        /\ UNCHANGED <<s, gh, kill>>

Next == \/ \E c \in Chains : Proc(c) \/ ResolveA(c) \/ ResolveS(c) \/ ResolveA0(c) \/ Crash(c) \/ Rebuild(c)
        \/ Kill \/ Flip

Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ \A c \in Chains : WF_vars(Proc(c)) /\ WF_vars(ResolveA(c))
                                    /\ WF_vars(ResolveS(c)) /\ WF_vars(ResolveA0(c))

(* The side-by-side configuration runs the two chains on identical         *)
(* fixtures (4.10 oracle "Order": same side, same path), as a CONSTRAINT.  *)
SameFixture == \A c, d \in Chains : s[c].st # "idle" /\ s[d].st # "idle" =>
                 s[c].side = s[d].side /\ s[c].ex = s[d].ex
(* ... one chain at a time: the chains share no variable but the fixed     *)
(* environment, so running them in turn reaches every pair of final       *)
(* records the free interleaving reaches, without its product of states.  *)
Busy(c) == s[c].st \notin {"idle", "armed"} \cup Terminal
OneAtATime == \A c, d \in Chains : c # d => ~(Busy(c) /\ Busy(d))

-----------------------------------------------------------------------------
(* Invariants (4.10) *)

TypeOK == /\ \A c \in Chains : s[c].gi \in 1..NG + 1 /\ s[c].allow \in 0..Req /\ s[c].tol \in 0..2
          /\ view \in {"FRESH", "STALE"}

SameOrder == /\ \A c \in Chains : s[c].armedS => s[c].armS = ORDER
             /\ \A c, d \in Chains : s[c].armedS /\ s[d].armedS => s[c].armS = s[d].armS

NoArmBeforeGates == \A c \in Chains :
                      /\ s[c].armedA => Group1 \subseteq s[c].armA
                      /\ s[c].armedS => AllGates \subseteq Range(s[c].armS)

UnreadRefuses == ~gh.u

SellNeverWidens == \A c \in Chains : s[c].armedS /\ s[c].side = "SELL" => s[c].tol <= s[c].tolFirst

WithinBalance == \A c \in Chains : s[c].armedS /\ s[c].side = "SELL" => s[c].amt <= s[c].qty

FeeWithinCeiling == \A c \in Chains : ~s[c].ex =>
                      /\ (s[c].armedS => s[c].sFee <= Ceil)
                      /\ (s[c].armedA => s[c].aFee <= Ceil)

BoundInBytes == \A c \in Chains : s[c].armedS => s[c].sBound

NoPublicOnSignPath == ~gh.pub

RefusalLeavesNothing == \A c \in Chains : s[c].st \in Terminal =>
                          s[c].allow = 0 /\ s[c].appr # "armed" /\ s[c].a0 # "armed"

SellNeedsNoBuyInput == \A c \in Chains : s[c].side = "SELL" => s[c].code \notin BuyOnlyCodes

ExitNotBlockedByView == \A c \in Chains : s[c].ex => s[c].code # "VIEW_NOT_FRESH"

(* Enforcement-set invariants *)
ShadowNeverRefuses == \A c \in Chains : s[c].rg # "none" => s[c].rg \in EnfOf(c)

SameEnforced == \A c, d \in Chains :
                  s[c].st # "idle" /\ s[d].st # "idle" /\ s[c].side = s[d].side /\ s[c].ex = s[d].ex
                  => EnfOf(c) = EnfOf(d)

(* Liveness, under model: every confirmed approval is followed by a   *)
(* confirmed swap or a confirmed approve0 (both leave the allowance zero). *)
AllowanceClears == \A c \in HAS_APPROVAL :
                     (s[c].appr = "confirmed") ~> (s[c].swap = "confirmed" \/ s[c].a0 = "confirmed")

-----------------------------------------------------------------------------
(* Witnesses: each must be VIOLATED (the situation is reachable) *)

W_full_buy == ~(\A c \in Chains : s[c].st = "done" /\ s[c].side = "BUY")
W_full_sell == ~(\A c \in Chains : s[c].st = "done" /\ s[c].side = "SELL")
W_exit_while_stale == ~(\E c \in Chains : s[c].st = "done" /\ s[c].ex /\ s[c].staleExit)
W_refused_after_approval == ~(\E c \in HAS_APPROVAL :
                                /\ s[c].st = "aborted" /\ s[c].side = "SELL"
                                /\ s[c].code = "MINOUT_NOT_BOUND"
                                /\ s[c].appr = "confirmed" /\ s[c].a0 = "confirmed" /\ s[c].allow = 0)
W_sell_capped == ~(\E c \in Chains : s[c].st = "done" /\ s[c].side = "SELL" /\ s[c].capped)
W_failover == ~gh.fo
W_sell_policy_invalid == ~(\E c \in Chains : s[c].st = "done" /\ s[c].side = "SELL" /\ s[c].polBad)
=============================================================================
