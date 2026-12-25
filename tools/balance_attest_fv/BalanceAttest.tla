---------------------------- MODULE BalanceAttest ----------------------------
\* design item A5 (addendum A5, A4.3, A4.5; ratified spec R-2) - the attested balance
\* attestation: the producer's per-token credit step and the consumer's
\* FRESH / STALE / UNKNOWN verdict. Model only: no limit, fee or tolerance
\* number appears here; prices are abstract levels and every check against a
\* bound is a boolean the world chooses.
\*
\* Two tokens on two chains: token "t1" is held on Base (row "r_base"), token
\* "t2" on Solana (row "r_sol"). One price row per token, one balance row per
\* (token, chain).
\*
\* ONE STEP = ONE PUBLISH. Every action is one producer tick:
\* the fake world changes in the named way, then valuation attestation tick runs
\* once (attest_producer.build_document + the per-symbol credit step), then the
\* consumer valuation attestation evaluator reads the published document
\* at the same now. Verdict below is that consumer call; a model-based test
\* (the model-based conformance test) replays each action
\* against the real code and compares the published credit rows and Verdict.
\*
\* Actions and the real operation each one stands for:
\*   Tick                 run_tick with the world unchanged (a plain 30 s tick).
\*   PriceMoves(t, d)     both quotes (primary and cross) of t move one level
\*                        up or down, staying in tolerance and fresh.
\*   PriceMissing(t)      the world returns no primary (or no cross) quote for
\*                        t: the price row has no pair (reason price_source).
\*   SourceDiverges(t)    t's cross quote moves outside the deciding tolerance:
\*                        divergence_decision(...).decides is "dr127_s3"
\*                        (DIVERGENCE_RULE): the tolerance is
\*                        min(2 %, max(b, pair)), or 2 % with no b; reason divergence.
\*   PriceAge(t)          t's quote publish_time is older than OLDEST_MAX_S at
\*                        now (reason oldest).
\*   PriceRecovers(t)     both quotes present again, in tolerance, fresh, at the
\*                        last observed level.
\*   BalanceRead(r, k)    the producer's reads for balance row r are of kind k:
\*                          "two_agree"     two reads, distinct operators
\*                                          (attest_producer.operator_org /
\*                                          endpoint_key), same atoms,
\*                                          decimals, height (and block hash
\*                                          on Base), fresh;
\*                          "one"           a single read;
\*                          "same_operator" two reads, one operator;
\*                          "disagree"      two distinct-operator reads whose
\*                                          atoms differ.
\*                        _quorum_fail after R-2: anything but two_agree fails,
\*                        on BOTH chains (reason quorum).
\*   Age(r)               row r's read is two_agree but its older of
\*                        observed_at / read_block_time is past BALANCE_MAX_S
\*                        (still inside OLDEST_MAX_S) at now (reason
\*                        balance_age).
\*   Persist(t)           T_PERSIST passes over ticks with the world unchanged
\*                        while t's up-move is pending (now - first_seen >=
\*                        T_PERSIST in balance_credit_state.json).
\*   HistoryMatures(t)    the price store (price_obs) gains LOOKBACK of
\*                        same-source rows for t, so move_bound.b_h(...) is not
\*                        None: t stops being young. seed_b returns None (O-1).
\*
\* Credit step (balance_lim.credit_value, applied per symbol in run_tick; A4.3):
\*   no price pair            -> no credit row (status "none"), state kept
\*   first sight              -> observed,               "ok"
\*   observed <= previous     -> observed (down in full), "ok"
\*   up, not persisted        -> previous,               "pending"
\*   up, persisted, b known   -> min(observed, previous * e^b), "ok"
\*                               (e^b abstracted as one level: Cap(p) = p + 1)
\*   up, persisted, b missing -> previous,               "young"
\* A token is young when its b is None (bKnown = FALSE), whatever its move.
\* run_tick never touches schema_ok: a young token never changes book state.
\*
\* Consumer (evaluate_attestation): UNKNOWN on price_source, divergence,
\* quorum, balance_without_price, or credit (a priced symbol without exactly
\* one credit row with 0 < credited <= validated price); else STALE on
\* balance_age or oldest; else FRESH. No document yet: MISSING.
\*
\* Mutants (cfg Mutant = ...), each rejected by exactly one invariant:
\*   "quorum_of_one"        a single read is quorum on Base (main before R-2,
\*                          _quorum_fail `len(reads) < 2 -> chain == solana`)
\*                                                  -> FreshImpliesQuorum
\*   "stale_balance_fresh"  the balance_age check is skipped
\*                                                  -> FreshImpliesInputsFresh
\*   "divergence_skipped"   the divergence check is skipped
\*                                                  -> FreshImpliesSourcesAgree
\*   "young_forces_unknown" a "young" credit status flips schema_ok (main's
\*                          run_tick `jump_status == "unknown"`)
\*                                                  -> YoungNeverUnknown
\*   "young_credits_up"     a persisted up-move with b missing is credited at
\*                          observed               -> YoungUpMoveCreditsZero
\* Witnesses (TLC reports the W_ invariant violated = the state is reachable):
\*   W_fresh_with_young          book FRESH while a token's up-move is held
\*                               back as young
\*   W_unknown_on_missing_price  book UNKNOWN because a price is missing
EXTENDS Naturals

CONSTANTS Mutant, MaxLevel

ASSUME MaxLevel \in Nat /\ MaxLevel >= 2

Mutants == {"none", "quorum_of_one", "stale_balance_fresh", "divergence_skipped",
            "young_forces_unknown", "young_credits_up"}
ASSUME Mutant \in Mutants

Tokens == {"t1", "t2"}
Rows == {"r_base", "r_sol"}
RowToken == [r \in Rows |-> IF r = "r_base" THEN "t1" ELSE "t2"]
RowChain == [r \in Rows |-> IF r = "r_base" THEN "base" ELSE "solana"]

Levels == 1..MaxLevel
None == 0
PriceRowKinds == {"ok", "missing", "diverged", "old"}
ReadKinds == {"two_agree", "one", "same_operator", "disagree"}
BalRowKinds == ReadKinds \cup {"old"}
Statuses == {"none", "ok", "pending", "young"}

VARIABLES
    published,   \* a document exists (balance_attestation.json)
    obs,         \* t -> observed (validated primary) price level
    pxRow,       \* t -> price row condition
    balRow,      \* r -> balance row condition (reads kind, or "old")
    bKnown,      \* t -> b is known (>= LOOKBACK of same-source history)
    prev,        \* t -> credit state: previous credited level, None at first sight
    persisted,   \* t -> the pending up-move has lasted T_PERSIST
    status,      \* t -> published credit row status ("none": no row)
    upCredited   \* t -> history: the last tick credited above the previous credited

vars == <<published, obs, pxRow, balRow, bKnown, prev, persisted, status, upCredited>>

Min(a, b) == IF a < b THEN a ELSE b
Cap(p) == Min(p + 1, MaxLevel)

Young(t) == ~bKnown[t]
HasRow(t) == status[t] # "none"
Credited(t) == IF HasRow(t) THEN prev[t] ELSE None

\* ------------------------------------------------------------------ consumer
TwoDistinctAgree(r) == balRow[r] \in {"two_agree", "old"}
QuorumPasses(r) ==
    \/ TwoDistinctAgree(r)
    \/ (Mutant = "quorum_of_one" /\ RowChain[r] = "base" /\ balRow[r] = "one")
DivergenceChecked == Mutant # "divergence_skipped"
Priced(t) == pxRow[t] \in {"ok", "old"} \/ (~DivergenceChecked /\ pxRow[t] = "diverged")
CreditDefect(t) == Priced(t) /\ (~HasRow(t) \/ prev[t] = None \/ prev[t] > obs[t])

UnknownCause ==
    \/ \E t \in Tokens : pxRow[t] = "missing"                          \* price_source
    \/ \E t \in Tokens : DivergenceChecked /\ pxRow[t] = "diverged"    \* divergence
    \/ \E r \in Rows : ~QuorumPasses(r)                                \* quorum
    \/ \E r \in Rows : QuorumPasses(r) /\ ~Priced(RowToken[r])         \* balance_without_price
    \/ \E t \in Tokens : CreditDefect(t)                               \* credit
    \/ (Mutant = "young_forces_unknown" /\ \E t \in Tokens : status[t] = "young") \* schema
StaleCause ==
    \/ \E r \in Rows : Mutant # "stale_balance_fresh" /\ QuorumPasses(r) /\ balRow[r] = "old" \* balance_age
    \/ \E t \in Tokens : pxRow[t] = "old"                                                    \* oldest

Verdict ==
    IF ~published THEN "MISSING"
    ELSE IF UnknownCause THEN "UNKNOWN"
    ELSE IF StaleCause THEN "STALE"
    ELSE "FRESH"

\* ------------------------------------------------------------------ producer credit step
\* Result of balance_lim.credit_value for one token given the post-change world.
\* <<credited, status>>; credited None with status "none" when there is no pair.
CreditOf(o, row, p, per, bk) ==
    IF row = "missing" THEN <<p, "none">>
    ELSE IF p = None THEN <<o, "ok">>
    ELSE IF o <= p THEN <<o, "ok">>
    ELSE IF ~per THEN <<p, "pending">>
    ELSE IF bk THEN <<Min(o, Cap(p)), "ok">>
    ELSE IF Mutant = "young_credits_up" THEN <<o, "ok">>
    ELSE <<p, "young">>

\* One run_tick over the post-change obs', pxRow', persisted0, bKnown'.
Publish(persisted0) ==
    LET C == [t \in Tokens |-> CreditOf(obs'[t], pxRow'[t], prev[t], persisted0[t], bKnown'[t])] IN
    /\ published' = TRUE
    /\ prev' = [t \in Tokens |-> C[t][1]]
    /\ status' = [t \in Tokens |-> C[t][2]]
    /\ persisted' = [t \in Tokens |-> IF C[t][2] = "ok" THEN FALSE ELSE persisted0[t]]
    /\ upCredited' = [t \in Tokens |-> C[t][2] # "none" /\ prev[t] # None /\ C[t][1] > prev[t]]

Init ==
    /\ published = FALSE
    /\ obs \in [Tokens -> Levels]
    /\ pxRow = [t \in Tokens |-> "ok"]
    /\ balRow = [r \in Rows |-> "two_agree"]
    /\ bKnown = [t \in Tokens |-> FALSE]
    /\ prev = [t \in Tokens |-> None]
    /\ persisted = [t \in Tokens |-> FALSE]
    /\ status = [t \in Tokens |-> "none"]
    /\ upCredited = [t \in Tokens |-> FALSE]

Tick ==
    /\ UNCHANGED <<obs, pxRow, balRow, bKnown>>
    /\ Publish(persisted)

PriceMoves(t, d) ==
    /\ pxRow[t] # "missing"
    /\ IF d = "up" THEN obs[t] < MaxLevel ELSE obs[t] > 1
    /\ obs' = [obs EXCEPT ![t] = IF d = "up" THEN @ + 1 ELSE @ - 1]
    /\ pxRow' = [pxRow EXCEPT ![t] = "ok"]
    /\ UNCHANGED <<balRow, bKnown>>
    /\ Publish(persisted)

PriceMissing(t) ==
    /\ pxRow[t] # "missing"
    /\ pxRow' = [pxRow EXCEPT ![t] = "missing"]
    /\ UNCHANGED <<obs, balRow, bKnown>>
    /\ Publish(persisted)

SourceDiverges(t) ==
    /\ pxRow[t] # "diverged"
    /\ pxRow' = [pxRow EXCEPT ![t] = "diverged"]
    /\ UNCHANGED <<obs, balRow, bKnown>>
    /\ Publish(persisted)

PriceAge(t) ==
    /\ pxRow[t] # "old"
    /\ pxRow' = [pxRow EXCEPT ![t] = "old"]
    /\ UNCHANGED <<obs, balRow, bKnown>>
    /\ Publish(persisted)

PriceRecovers(t) ==
    /\ pxRow[t] # "ok"
    /\ pxRow' = [pxRow EXCEPT ![t] = "ok"]
    /\ UNCHANGED <<obs, balRow, bKnown>>
    /\ Publish(persisted)

BalanceRead(r, k) ==
    /\ balRow[r] # k
    /\ balRow' = [balRow EXCEPT ![r] = k]
    /\ UNCHANGED <<obs, pxRow, bKnown>>
    /\ Publish(persisted)

Age(r) ==
    /\ balRow[r] = "two_agree"
    /\ balRow' = [balRow EXCEPT ![r] = "old"]
    /\ UNCHANGED <<obs, pxRow, bKnown>>
    /\ Publish(persisted)

Persist(t) ==
    /\ status[t] = "pending"
    /\ UNCHANGED <<obs, pxRow, balRow, bKnown>>
    /\ Publish([persisted EXCEPT ![t] = TRUE])

HistoryMatures(t) ==
    /\ ~bKnown[t]
    /\ bKnown' = [bKnown EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<obs, pxRow, balRow>>
    /\ Publish(persisted)

Next ==
    \/ Tick
    \/ \E t \in Tokens :
         \/ \E d \in {"up", "down"} : PriceMoves(t, d)
         \/ PriceMissing(t)
         \/ SourceDiverges(t)
         \/ PriceAge(t)
         \/ PriceRecovers(t)
         \/ Persist(t)
         \/ HistoryMatures(t)
    \/ \E r \in Rows :
         \/ \E k \in ReadKinds : BalanceRead(r, k)
         \/ Age(r)

Spec == Init /\ [][Next]_vars

\* ------------------------------------------------------------------ invariants
TypeOK ==
    /\ published \in BOOLEAN
    /\ obs \in [Tokens -> Levels]
    /\ pxRow \in [Tokens -> PriceRowKinds]
    /\ balRow \in [Rows -> BalRowKinds]
    /\ bKnown \in [Tokens -> BOOLEAN]
    /\ prev \in [Tokens -> Levels \cup {None}]
    /\ persisted \in [Tokens -> BOOLEAN]
    /\ status \in [Tokens -> Statuses]
    /\ upCredited \in [Tokens -> BOOLEAN]

\* FRESH only if every balance and price is inside its age bound.
FreshImpliesInputsFresh ==
    Verdict = "FRESH" =>
        /\ \A r \in Rows : balRow[r] # "old"
        /\ \A t \in Tokens : pxRow[t] # "old"

\* FRESH only if every balance row has two reads from distinct operators that agree (both chains).
FreshImpliesQuorum ==
    Verdict = "FRESH" => \A r \in Rows : TwoDistinctAgree(r)

\* FRESH only if every price pair is present and inside the deciding tolerance.
FreshImpliesSourcesAgree ==
    Verdict = "FRESH" => \A t \in Tokens : pxRow[t] \in {"ok", "old"}

\* A young token alone never moves the book out of FRESH: with a young token and
\* no input cause (document, price row, balance row, credit defect), the book is FRESH.
InputCause ==
    \/ ~published
    \/ \E r \in Rows : balRow[r] # "two_agree"
    \/ \E t \in Tokens : pxRow[t] # "ok"
    \/ \E t \in Tokens : CreditDefect(t)
YoungNeverUnknown ==
    ((\E t \in Tokens : Young(t)) /\ ~InputCause) => Verdict = "FRESH"

\* A published credit row never credits above the observed price.
CreditNeverAboveObserved ==
    \A t \in Tokens : HasRow(t) => prev[t] # None /\ prev[t] <= obs[t]

\* A young token's up-move is credited zero: the credited price never rises while young.
YoungUpMoveCreditsZero ==
    \A t \in Tokens : Young(t) => ~upCredited[t]

\* ------------------------------------------------------------------ witnesses
W_fresh_with_young ==
    ~(Verdict = "FRESH" /\ \E t \in Tokens : Young(t) /\ status[t] = "young")

W_unknown_on_missing_price ==
    ~(Verdict = "UNKNOWN" /\ \E t \in Tokens : pxRow[t] = "missing")
=============================================================================
