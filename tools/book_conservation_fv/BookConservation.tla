-------------------------- MODULE BookConservation --------------------------
(***************************************************************************)
(* Model conservation model, formal specification    *)
(* section 5.7.                                                            *)
(*                                                                         *)
(* One book on two chains. The attested rows are the registered assets     *)
(* (USDC on Base, USDC on Solana, native SOL, one Base token in a token    *)
(* sleeve) plus, once it arrives, a token nobody registered. The same      *)
(* symbol (USDC) exists on both chains. Prices are keyed by symbol, as in  *)
(* the attestation. Values are small integers (one unit = one USD).        *)
(*                                                                         *)
(* Environment: trim, buy, redeploy (a buy backed by a locked claim), gas  *)
(* refill, transfer out; each pays Fee. Claims are credited, reserved,     *)
(* debited (transfer out) and released. Prices move. A read fails and      *)
(* recovers. An unregistered token arrives.                                *)
(*                                                                         *)
(* The conservation model under test is the set of operators Positions, PosBucket, *)
(* Bucket, CashOf and FreeOf. ReaderTotal is the attestation's own sum over  *)
(* rows, independent of the model: Conserved is a real cross-check.        *)
(*                                                                         *)
(* MUTANT selects one deliberate defect (section 5.7 mutant table) or      *)
(* "none". Claims are one counter per chain: the kinds (locked, gas        *)
(* reserve, transfer reserved) are lines that sum, and no invariant here   *)
(* depends on which line a unit sits in.                                   *)
(*                                                                         *)
(* Operator -> implementing function:                                      *)
(*   ReaderTotal          valuation attestation evaluator (total sum)     *)
(*   Fresh              AttestView.state == FRESH (every row read)            *)
(*   PosKey/Positions   conservation model builder: one Position per SYMBOL:chain    *)
(*                      row, asset_id = (chain, address)                   *)
(*   PosBucket          sleeve lookup / UNASSIGNED     *)
(*   Bucket, Total      conservation model builder buckets{} and the conservation    *)
(*                      check against view.total                             *)
(*   CashOf, FreeOf     cash statement builder                          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS MUTANT, MaxQ, MaxU, MaxP, MaxC, Fee

ASSUME MUTANT \in {"none", "claims_added_to_cash", "keyed_by_symbol", "unread_as_zero",
                   "drop_unassigned", "native_dropped"}

Chains == {"base", "solana"}
Buckets == {"ANCHORS", "AGENT_CORE", "FRONTIER", "CASH", "OPERATING", "UNASSIGNED"}
AllRows == {"UB", "US", "SOL", "TOK", "JUNK"}
Registered == {"UB", "US", "SOL", "TOK"}
Native == {"SOL"}
Moving == {"TOK", "SOL"}          \* symbols whose price moves; USDC is 1, JUNK is 1

ChainOf(r) == CASE r = "UB" -> "base" [] r = "US" -> "solana" [] r = "SOL" -> "solana"
                [] r = "TOK" -> "base" [] r = "JUNK" -> "base"
SymOf(r) == CASE r = "UB" -> "USDC" [] r = "US" -> "USDC" [] r = "SOL" -> "SOL"
               [] r = "TOK" -> "TOK" [] r = "JUNK" -> "JUNK"
SleeveOf(r) == CASE r \in {"UB", "US"} -> "CASH" [] r = "SOL" -> "OPERATING" [] r = "TOK" -> "ANCHORS"
UsdcOf(c) == IF c = "base" THEN "UB" ELSE "US"

VARIABLES qty, px, read, claims, trimmed, redeployed
vars == <<qty, px, read, claims, trimmed, redeployed>>

Price(s) == IF s \in Moving THEN px[s] ELSE 1
Val(r) == qty[r] * Price(SymOf(r))

RECURSIVE SumOver(_, _)
SumOver(f, S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + SumOver(f, S \ {x})

(* Attested rows: every registered member always has a row; the stray token once it arrived. *)
Rows == Registered \cup (IF qty["JUNK"] > 0 THEN {"JUNK"} ELSE {})
Fresh == \A r \in Rows : read[r]
ReaderTotal == SumOver([r \in Rows |-> Val(r)], Rows)

Known(n) == [k |-> TRUE, v |-> n]
Unk == [k |-> FALSE, v |-> 0]

(* ---------------- the conservation model ---------------- *)
PosKey(r) == IF MUTANT = "keyed_by_symbol" THEN <<SymOf(r)>> ELSE <<ChainOf(r), SymOf(r)>>
Positions == {PosKey(r) : r \in Rows}
(* Keyed by symbol, the second row with the same key overwrites the first. *)
Covers(p) == IF MUTANT = "keyed_by_symbol"
               THEN {CHOOSE r \in Rows : PosKey(r) = p}
               ELSE {r \in Rows : PosKey(r) = p}
PosRow(p) == CHOOSE r \in Covers(p) : TRUE
PosVal(p) == SumOver([r \in Covers(p) |-> Val(r)], Covers(p))
PosBucket(p) ==
  LET r == PosRow(p) IN
  IF r \in Native /\ MUTANT = "native_dropped" THEN "DROPPED"
  ELSE IF r \in Registered THEN SleeveOf(r)
  ELSE IF MUTANT = "drop_unassigned" THEN "DROPPED"
  ELSE "UNASSIGNED"
ClaimsTotal == claims["base"] + claims["solana"]
Bucket(b) == SumOver([p \in Positions |-> IF PosBucket(p) = b THEN PosVal(p) ELSE 0], Positions)
             + (IF b = "CASH" /\ MUTANT = "claims_added_to_cash" THEN ClaimsTotal ELSE 0)
Total == SumOver([b \in Buckets |-> Bucket(b)], Buckets)
ModelTotal == IF Fresh THEN Known(Total) ELSE Unk

CashOf(c) == IF read[UsdcOf(c)]
               THEN Known(Val(UsdcOf(c)) + (IF MUTANT = "claims_added_to_cash" THEN claims[c] ELSE 0))
               ELSE IF MUTANT = "unread_as_zero" THEN Known(0) ELSE Unk
FreeOf(c) == IF CashOf(c).k THEN Known(CashOf(c).v - claims[c]) ELSE Unk

(* ---------------- invariants (section 5.7) ---------------- *)
TypeOK ==
  /\ qty \in [AllRows -> 0..MaxU]
  /\ px \in [Moving -> 1..MaxP]
  /\ read \in [AllRows -> BOOLEAN]
  /\ claims \in [Chains -> 0..MaxC]
  /\ trimmed \in BOOLEAN /\ redeployed \in BOOLEAN

Partition == \A r \in Rows :
  Cardinality({p \in Positions : r \in Covers(p) /\ PosBucket(p) \in Buckets}) = 1

Conserved == Fresh => Total = ReaderTotal

ClaimsInsideCash == \A c \in Chains :
  read[UsdcOf(c)] => /\ claims[c] <= Val(UsdcOf(c))
                     /\ FreeOf(c) = Known(Val(UsdcOf(c)) - claims[c])

UnreadIsUnknown ==
  /\ \A c \in Chains : ~read[UsdcOf(c)] => (CashOf(c) = Unk /\ FreeOf(c) = Unk)
  /\ ~Fresh => ModelTotal = Unk

TwoChainsTwoAssets == \A r1, r2 \in Rows :
  (SymOf(r1) = SymOf(r2) /\ ChainOf(r1) # ChainOf(r2)) => PosKey(r1) # PosKey(r2)

(* ---------------- environment ---------------- *)
Init ==
  /\ qty = [r \in AllRows |-> CASE r = "UB" -> 2 [] r = "US" -> 1 [] r = "SOL" -> 1
                                [] r = "TOK" -> 1 [] r = "JUNK" -> 0]
  /\ px = [s \in Moving |-> 1]
  /\ read = [r \in AllRows |-> TRUE]
  /\ claims = [c \in Chains |-> 0]
  /\ trimmed = FALSE
  /\ redeployed = FALSE

FreeU(c) == qty[UsdcOf(c)] - claims[c]

(* Trim one TOK unit: proceeds to Base USDC, minus the fee. *)
Trim ==
  /\ qty["TOK"] >= 1
  /\ Price("TOK") >= Fee
  /\ qty["UB"] + Price("TOK") - Fee <= MaxU
  /\ qty' = [qty EXCEPT !["TOK"] = @ - 1, !["UB"] = @ + Price("TOK") - Fee]
  /\ trimmed' = TRUE
  /\ UNCHANGED <<px, read, claims, redeployed>>

(* Buy one TOK unit from free Base cash. *)
Buy ==
  /\ qty["TOK"] < MaxQ
  /\ FreeU("base") >= Price("TOK") + Fee
  /\ qty' = [qty EXCEPT !["TOK"] = @ + 1, !["UB"] = @ - Price("TOK") - Fee]
  /\ UNCHANGED <<px, read, claims, trimmed, redeployed>>

(* Redeploy: a buy of the trimmed token backed by its locked claim, which is debited. *)
Redeploy ==
  /\ trimmed
  /\ qty["TOK"] < MaxQ
  /\ claims["base"] >= Price("TOK")
  /\ qty["UB"] - Price("TOK") - Fee >= claims["base"] - Price("TOK")
  /\ qty' = [qty EXCEPT !["TOK"] = @ + 1, !["UB"] = @ - Price("TOK") - Fee]
  /\ claims' = [claims EXCEPT !["base"] = @ - Price("TOK")]
  /\ redeployed' = TRUE
  /\ UNCHANGED <<px, read, trimmed>>

(* Gas refill on Solana: USDC buys native SOL (OPERATING stays inside book total). *)
GasRefill ==
  /\ qty["SOL"] < MaxQ
  /\ FreeU("solana") >= Price("SOL") + Fee
  /\ qty' = [qty EXCEPT !["SOL"] = @ + 1, !["US"] = @ - Price("SOL") - Fee]
  /\ UNCHANGED <<px, read, claims, trimmed, redeployed>>

(* Claims: credit a locked claim or reserve a transfer (same arithmetic), only from free cash. *)
Credit(c) ==
  /\ claims[c] < MaxC
  /\ FreeU(c) >= 1
  /\ claims' = [claims EXCEPT ![c] = @ + 1]
  /\ UNCHANGED <<qty, px, read, trimmed, redeployed>>

Release(c) ==
  /\ claims[c] >= 1
  /\ claims' = [claims EXCEPT ![c] = @ - 1]
  /\ UNCHANGED <<qty, px, read, trimmed, redeployed>>

(* Transfer out: a reserved unit leaves the book (debit), plus the fee from free cash. *)
TransferOut(c) ==
  /\ claims[c] >= 1
  /\ qty[UsdcOf(c)] - 1 - Fee >= claims[c] - 1
  /\ qty' = [qty EXCEPT ![UsdcOf(c)] = @ - 1 - Fee]
  /\ claims' = [claims EXCEPT ![c] = @ - 1]
  /\ UNCHANGED <<px, read, trimmed, redeployed>>

PriceMove(s) ==
  /\ \E p \in 1..MaxP : p # px[s] /\ px' = [px EXCEPT ![s] = p]
  /\ UNCHANGED <<qty, read, claims, trimmed, redeployed>>

(* One read fails at a time; recovery restores every read. *)
ReadFail(r) ==
  /\ r \in Rows
  /\ \A x \in AllRows : read[x]
  /\ read' = [read EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<qty, px, claims, trimmed, redeployed>>

ReadOk ==
  /\ \E x \in AllRows : ~read[x]
  /\ read' = [x \in AllRows |-> TRUE]
  /\ UNCHANGED <<qty, px, claims, trimmed, redeployed>>

(* A token nobody registered arrives in the wallet. *)
Arrive ==
  /\ qty["JUNK"] = 0
  /\ qty' = [qty EXCEPT !["JUNK"] = 1]
  /\ UNCHANGED <<px, read, claims, trimmed, redeployed>>

TradeStep == Trim \/ Buy \/ Redeploy \/ GasRefill

Next ==
  \/ TradeStep
  \/ \E c \in Chains : Credit(c) \/ Release(c) \/ TransferOut(c)
  \/ \E s \in Moving : PriceMove(s)
  \/ \E r \in AllRows : ReadFail(r)
  \/ ReadOk
  \/ Arrive

Spec == Init /\ [][Next]_vars

(* A trim or a buy changes book total by the fee and nothing else (action property). *)
TradeNeutral == [][TradeStep => Total' = Total - Fee]_vars

(* ---------------- witnesses: TLC must report each violated (reachable) ---------------- *)
(* A trim and a later redeploy that returns value to the same sleeve. *)
W_trim_redeploy == ~(trimmed /\ redeployed /\ Fresh /\ Bucket("ANCHORS") > 0)
(* A view with an unassigned token that still conserves. *)
W_unassigned_conserves == ~(Fresh /\ "JUNK" \in Rows /\ Bucket("UNASSIGNED") > 0 /\ Total = ReaderTotal)
=============================================================================
