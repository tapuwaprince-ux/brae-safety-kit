------------------------------- MODULE ArmGate -------------------------------
(***************************************************************************)
(* Model arm gate, formal specification, with    *)
(* decisions 8-11 and corrections C-2 and C-7 (section 11).                *)
(*                                                                         *)
(* One engine root. The environment may at any step: deploy a different   *)
(* release sha, move any arm check between TRUE / FALSE / UNKNOWN (also    *)
(* after arming), toggle the owner's trim flag, and supply or withdraw a   *)
(* book-value buy limit. The limit does not exist in this bundle; letting the     *)
(* environment supply one models a later model, so that NoBuy rests on  *)
(* the arm bit as well as on model limit gate (decision 9).           *)
(*                                                                         *)
(* Buys arrive by four entries (cycle, redeploy, strategy runner, manual). *)
(* Trims arrive from the profit pass through three readers of the trim     *)
(* decision (C-2). Each reader is modelled as an independent gate to the   *)
(* signer. In the code the loop path also passes the ladder, and the       *)
(* helper's present call sites choose halt-or-degrade; treating every      *)
(* reader as a gate is the conservative choice and requires all three to   *)
(* use the one function (C-2: "all three agree").                          *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (README mutant table) or "none".   *)
(* MUTANT_AT names the entry or reader a local mutant applies to.          *)
(* ROLLBACK lets Deploy return to a sha deployed before (see README).      *)
(*                                                                         *)
(* Action -> implementing function (contract names, suite / S4):         *)
(*   Arm          banking_arm_ceremony arm step: arm_checks.run() (B7-2),  *)
(*                writes banking_arm.json {state, bits, release_sha,       *)
(*                checks_digest}; only bits.trims settable (B7-3)          *)
(*   Disarm       banking_arm.disarm (B7-6: no checks, always succeeds)    *)
(*   Deploy       a release changes release_identity.current_identity      *)
(*   Buy(e)       trading_mode.check_live_buy_window: model limit     *)
(*                check, then banking_arm.buys_armed() last (B7-5, C-7)    *)
(*   Trim(r)      banking_arm.trims_live(owner_flag) at the three readers: *)
(*                loop    pipeline_integrator :626-630 (inline read today) *)
(*                helper  pipeline_integrator._execute_trims_enabled :522  *)
(*                ladder  profit_taker._shadow_trim_if_disabled :234       *)
(*   EffectiveState  banking_arm.effective_state (B7-1)                    *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Shas, Checks, MUTANT, MUTANT_AT, ROLLBACK

Entries == {"cycle", "redeploy", "strategy_runner", "manual"}
Readers == {"loop", "helper", "ladder"}
Tri     == {"TRUE", "FALSE", "UNKNOWN"}
Bits    == {"trims", "buys", "transfers"}
States  == {"DISARMED", "BANKING_ONLY", "FULL"}       \* FULL is reserved, never settable
Mutants == {"none", "entry_skips_arm_bit", "sha_not_compared", "unknown_as_true",
            "trims_arm_only", "reader_flag_only", "disarm_needs_checks", "arm_bit_first"}
NoSha   == "-"

ASSUME MUTANT \in Mutants
ASSUME MUTANT_AT \in Entries \cup Readers \cup {"none"}
ASSUME ROLLBACK \in BOOLEAN
ASSUME Cardinality(Shas) >= 2 /\ NoSha \notin Shas
ASSUME Checks # {}

VARIABLES
  sha,            \* release sha currently deployed (release_identity.current_identity)
  seen,           \* shas deployed so far
  arm,            \* banking_arm.json: [state, sha, bits, digest]
  checks,         \* arm_checks.run() result per check, tri-state
  flag,           \* owner's flag profit_taker.kill_flags.execute_trims
  limit,          \* a book-value buy limit exists (model; FALSE in this bundle)
  staleSinceArm,  \* ghost: a Deploy happened after the last successful Arm
  last            \* ghost: what the last step did [act, who, ok, reason]

vars == <<sha, seen, arm, checks, flag, limit, staleSinceArm, last>>

NoBits  == [b \in Bits |-> FALSE]
ArmOff  == [state |-> "DISARMED", sha |-> NoSha, bits |-> NoBits,
            digest |-> [c \in Checks |-> "UNKNOWN"]]
Ev(a, w, ok, why) == [act |-> a, who |-> w, ok |-> ok, reason |-> why]

-----------------------------------------------------------------------------
(* Implementation functions (where the mutants live) *)

ShaMatches == IF MUTANT = "sha_not_compared" THEN TRUE ELSE arm.sha = sha

\* banking_arm.effective_state (B7-1): BANKING_ONLY only if stored so AND bound to the current sha
EffectiveState == IF arm.state = "BANKING_ONLY" /\ ShaMatches THEN "BANKING_ONLY" ELSE "DISARMED"

\* banking_arm.effective_bits: all FALSE unless effective
EffectiveBits == IF EffectiveState = "DISARMED" THEN NoBits ELSE arm.bits

\* banking_arm.trims_live(owner_flag) (B7-4, C-2)
TrimsLive(f) == f /\ EffectiveState = "BANKING_ONLY" /\ EffectiveBits["trims"]

\* the decision each reader takes: live (TRUE) or shadow (FALSE)
ReaderLive(r) ==
  CASE MUTANT = "trims_arm_only"                    -> EffectiveState = "BANKING_ONLY" /\ EffectiveBits["trims"]
    [] MUTANT = "reader_flag_only" /\ r = MUTANT_AT -> flag
    [] OTHER                                        -> TrimsLive(flag)

\* banking_arm.buys_armed (always FALSE in this bundle: bits.buys is never set)
BuysArmed == EffectiveBits["buys"]

ArmBitChecked(e) == ~(MUTANT = "entry_skips_arm_bit" /\ e = MUTANT_AT)

\* trading_mode.check_live_buy_window: model limit check first, the arm bit last (C-7)
BuyReason(e) ==
  IF MUTANT = "arm_bit_first"
  THEN IF ArmBitChecked(e) /\ ~BuysArmed THEN "BUYS_NOT_ARMED"
       ELSE IF ~limit THEN "BUY_AWAITS_LIMITS_CAP" ELSE "OK"
  ELSE IF ~limit THEN "BUY_AWAITS_LIMITS_CAP"
       ELSE IF ArmBitChecked(e) /\ ~BuysArmed THEN "BUYS_NOT_ARMED" ELSE "OK"

\* the arm step's reading of one check (UNKNOWN fails the arm, section 5.2)
CheckPasses(v) == v = "TRUE" \/ (MUTANT = "unknown_as_true" /\ v = "UNKNOWN")
ChecksPass == \A c \in Checks : CheckPasses(checks[c])
AllTrue(f) == \A c \in Checks : f[c] = "TRUE"

-----------------------------------------------------------------------------
(* Spec *)

Init == /\ sha \in Shas
        /\ seen = {sha}
        /\ arm = ArmOff
        /\ checks \in [Checks -> Tri]
        /\ flag \in BOOLEAN
        /\ limit = FALSE
        /\ staleSinceArm = FALSE
        /\ last = Ev("Init", "-", TRUE, "-")

(* Environment *)
Deploy == \E s \in Shas \ {sha} :
            /\ ROLLBACK \/ s \notin seen
            /\ sha' = s
            /\ seen' = seen \cup {s}
            /\ staleSinceArm' = TRUE
            /\ last' = Ev("Deploy", s, TRUE, "-")
            /\ UNCHANGED <<arm, checks, flag, limit>>

CheckDrift == \E c \in Checks, v \in Tri :
                /\ v # checks[c]
                /\ checks' = [checks EXCEPT ![c] = v]
                /\ last' = Ev("CheckDrift", c, TRUE, v)
                /\ UNCHANGED <<sha, seen, arm, flag, limit, staleSinceArm>>

ToggleFlag == /\ flag' = ~flag
              /\ last' = Ev("ToggleFlag", "-", TRUE, "-")
              /\ UNCHANGED <<sha, seen, arm, checks, limit, staleSinceArm>>

ToggleLimit == /\ limit' = ~limit
               /\ last' = Ev("ToggleLimit", "-", TRUE, "-")
               /\ UNCHANGED <<sha, seen, arm, checks, flag, staleSinceArm>>

(* Owner ceremony. The request may ask for any bit; only trims is stored (B7-3). *)
Arm == \E req \in [Bits -> BOOLEAN] :
         /\ IF ChecksPass
            THEN /\ arm' = [state |-> "BANKING_ONLY", sha |-> sha,
                            bits |-> [b \in Bits |-> IF b = "trims" THEN req["trims"] ELSE FALSE],
                            digest |-> checks]
                 /\ staleSinceArm' = FALSE
                 /\ last' = Ev("Arm", "-", TRUE, "OK")
            ELSE /\ UNCHANGED <<arm, staleSinceArm>>
                 /\ last' = Ev("Arm", "-", FALSE, "CHECK_FAILED")
         /\ UNCHANGED <<sha, seen, checks, flag, limit>>

Disarm == /\ MUTANT = "disarm_needs_checks" => AllTrue(checks)
          /\ arm' = ArmOff
          /\ last' = Ev("Disarm", "-", TRUE, "-")
          /\ UNCHANGED <<sha, seen, checks, flag, limit, staleSinceArm>>

(* Engine *)
Buy(e) == /\ last' = Ev("Buy", e, BuyReason(e) = "OK", BuyReason(e))
          /\ UNCHANGED <<sha, seen, arm, checks, flag, limit, staleSinceArm>>

Trim(r) == /\ last' = Ev("Trim", r, ReaderLive(r), IF ReaderLive(r) THEN "LIVE" ELSE "SHADOW")
           /\ UNCHANGED <<sha, seen, arm, checks, flag, limit, staleSinceArm>>

Next == \/ Deploy \/ CheckDrift \/ ToggleFlag \/ ToggleLimit
        \/ Arm \/ Disarm
        \/ \E e \in Entries : Buy(e)
        \/ \E r \in Readers : Trim(r)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Invariants. Each is stated against the spec (oracle), not against the    *)
(* implementation function that a mutant changes.                           *)

TypeOK == /\ sha \in Shas /\ seen \subseteq Shas /\ sha \in seen
          /\ arm.state \in States /\ arm.sha \in Shas \cup {NoSha}
          /\ arm.bits \in [Bits -> BOOLEAN] /\ arm.digest \in [Checks -> Tri]
          /\ checks \in [Checks -> Tri]
          /\ flag \in BOOLEAN /\ limit \in BOOLEAN /\ staleSinceArm \in BOOLEAN

\* No buy reaches a signer in any state (whatever the limit)
NoBuy == ~(last.act = "Buy" /\ last.ok)

\* A trim reaches a signer only with the owner's flag AND an arm for the current sha with bits.trims
TrimNeedsBoth == (last.act = "Trim" /\ last.ok) =>
                   /\ flag
                   /\ arm.state = "BANKING_ONLY" /\ arm.sha = sha /\ arm.bits["trims"]

\* Arm succeeds only when every check is TRUE at that step; the stored digest says so
ArmNeedsChecks == /\ (last.act = "Arm" /\ last.ok) => AllTrue(checks)
                  /\ arm.state = "BANKING_ONLY" => AllTrue(arm.digest)

\* After a Deploy the effective state is DISARMED until a new Arm
StaleArmIsOff == staleSinceArm => EffectiveState = "DISARMED"

\* Disarm is enabled in every state
DisarmAlways == ENABLED Disarm

\* Extra (B7-1, holds also with ROLLBACK): an effective arm is bound to the current sha
ShaBound == EffectiveState = "BANKING_ONLY" => arm.sha = sha

\* Extra (B7-3): FULL, bits.buys and bits.transfers are never stored
BitsLocked == arm.state # "FULL" /\ ~arm.bits["buys"] /\ ~arm.bits["transfers"]

\* Extra (C-2): the three readers take the same decision in every state
ReadersAgree == \A r1, r2 \in Readers : ReaderLive(r1) = ReaderLive(r2)

\* Extra (C-7): with no limit the refusal reason is still model
LimitReasonFirst == (last.act = "Buy" /\ ~limit) => last.reason = "BUY_AWAITS_LIMITS_CAP"

-----------------------------------------------------------------------------
(* Witnesses: each is violated iff its condition is reachable. *)

\* armed, then a trim signed
W_armed_trim_signed == ~(last.act = "Trim" /\ last.ok)

\* armed (flag on, bits.trims), then deployed, then a trim refused for that reason alone
W_deployed_trim_refused == ~(/\ last.act = "Trim" /\ ~last.ok
                             /\ flag /\ arm.state = "BANKING_ONLY" /\ arm.bits["trims"]
                             /\ staleSinceArm)

\* with ROLLBACK: deploying back to the armed sha makes the old arm effective again (B7-1)
W_rollback_rearms == ~(staleSinceArm /\ EffectiveState = "BANKING_ONLY")

=============================================================================
