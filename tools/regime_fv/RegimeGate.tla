----------------------------- MODULE RegimeGate -----------------------------
(***************************************************************************)
(* Model, formal specification          *)
(*                                                                         *)
(* A regime reading says whether it was measured; a buy is never sized     *)
(* from one that was not; a sell never waits for the regime; the shadow    *)
(* trend tightens at once and loosens only after its confirm count.        *)
(*                                                                         *)
(* Environment: a fetch succeeds or fails (outage); the cache ages past    *)
(* the TTL (Tick); the API path or the CLI path runs (up to MaxRuns times  *)
(* a cycle); every cycle a buy and a sell arrive; the trend detector sees  *)
(* any raw classification.                                                 *)
(*                                                                         *)
(* Action -> code:                                                         *)
(*   Produce(api, ok)      market_regime.get_current_regime: hit (Hit) or  *)
(*                         fresh path, real reading -> _stamp_measured      *)
(*   Produce(api, fail)    hit -> _mark_stale_keep_mtime (STALE, age kept); *)
(*                         fresh -> _fallback_details (FALLBACK, carried)   *)
(*   Produce(cli, ok/fail) market_regime.main(): _stamp_measured /          *)
(*                         _fallback_details(..., "..._cli")               *)
(*   SnapStatus            regime_snapshot.sentiment_from_cache and         *)
(*                         h4_buy_limit.regime_from_cache (MEASURED within  *)
(*                         TTL, else STALE / FALLBACK)                      *)
(*   Buy                   h4_buy_limit.live_buy_limit (0 unless MEASURED)  *)
(*   Sell                  no regime input (rule X-2)                       *)
(*   Step(raw)             regime_axes.step_trend (switch margin taken as   *)
(*                         cleared; a null margin disables loosening, which *)
(*                         satisfies TightenNowLoosenLater trivially)       *)
(*   Tick                  cache file age +1 cycle (capped at TTL+1)       *)
(*                                                                         *)
(* Ghost fields: cache.real (the stored reading was actually measured) and *)
(* cache.confirmed (no outage since it was measured). They are the ground  *)
(* truth the invariants judge the stored status against.                   *)
(*                                                                         *)
(* snap is the cycle's regime snapshot status. It is *)
(* measured at lock time (Tick starts the next cycle: regime_snapshot.     *)
(* measure) and, after every reading the cycle takes, given that reading's *)
(* status again (Produce: regime_snapshot.restatus via                     *)
(* market_regime._after_reading). A decision that reads the snapshot (the  *)
(* sleeve door, Buy) must read the status of the cycle's own fetch.        *)
(*                                                                         *)
(* SLICE: "gate" (producer, snapshot, orders; trend frozen), "trend"       *)
(* (detector only; producer idle), "witness" (gate plus a 3-cycle history).*)
(* The two halves share no variable, so checking them apart loses nothing. *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Names, TTL, MaxRuns, MUTANT, SLICE

ASSUME "NEUTRAL" \in Names /\ TTL \in Nat /\ MaxRuns \in Nat \ {0}
ASSUME MUTANT \in {"none", "fallback_as_neutral", "cli_path_unmarked", "silent_stale_hit",
                   "sell_waits_for_regime", "loosen_at_once", "snapshot_before_fetch"}
ASSUME SLICE \in {"gate", "trend", "witness"}

NONE == "none"
NEUTRAL == "NEUTRAL"
States == {"down", "range", "up", "FALLBACK"}
CONFIRM == 2                                  \* PT spec :191, :199

VARIABLES cache, lastReal, phase, runs, cur, hist,
          active, cand, count, lastRaw, lastRaw2, prevActive, snap

gateVars == <<cache, lastReal, runs, snap>>
trendVars == <<active, cand, count, lastRaw, lastRaw2, prevActive>>
vars == <<cache, lastReal, phase, runs, cur, hist, active, cand, count, lastRaw, lastRaw2, prevActive, snap>>

Carried == IF lastReal = NONE THEN NEUTRAL ELSE lastReal

Hit == cache.status # "NONE" /\ cache.age <= TTL

StatusOf(c) ==
  IF c.status = "MEASURED" /\ c.age <= TTL THEN "MEASURED"
  ELSE IF c.status \in {"MEASURED", "STALE"} THEN "STALE"
  ELSE "FALLBACK"

SnapStatus == StatusOf(cache)

Invented(st, n) == [status |-> st, name |-> n, real |-> FALSE, confirmed |-> FALSE, age |-> 0]

NewCur == [fail |-> FALSE, ok |-> FALSE, buy |-> "none", sell |-> "none", snapRead |-> "none"]

Init ==
  /\ cache = [status |-> "NONE", name |-> NEUTRAL, real |-> FALSE, confirmed |-> FALSE, age |-> 0]
  /\ lastReal = NONE
  /\ phase = "producer"
  /\ runs = 0
  /\ cur = NewCur
  /\ hist = <<>>
  /\ active = "FALLBACK" /\ cand = NONE /\ count = 0
  /\ lastRaw = "FALLBACK" /\ lastRaw2 = "FALLBACK" /\ prevActive = "FALLBACK"
  /\ snap = "FALLBACK"

FetchOk(n) ==
  /\ cache' = [status |-> "MEASURED", name |-> n, real |-> TRUE, confirmed |-> TRUE, age |-> 0]
  /\ lastReal' = n

ApiFail ==
  /\ IF Hit
       THEN IF MUTANT = "silent_stale_hit"
              THEN cache' = [cache EXCEPT !.confirmed = FALSE]
              ELSE cache' = [cache EXCEPT !.status = IF @ = "FALLBACK" THEN @ ELSE "STALE",
                                          !.confirmed = FALSE]
       ELSE IF MUTANT = "fallback_as_neutral"
              THEN cache' = Invented("MEASURED", NEUTRAL)
              ELSE cache' = Invented("FALLBACK", Carried)
  /\ UNCHANGED lastReal

CliFail ==
  /\ IF MUTANT = "cli_path_unmarked"
       THEN cache' = Invented("MEASURED", NEUTRAL)
       ELSE cache' = Invented("FALLBACK", Carried)
  /\ UNCHANGED lastReal

Produce ==
  /\ phase = "producer"
  /\ SLICE # "trend"
  /\ runs < MaxRuns
  /\ \E path \in {"api", "cli"}, ok \in BOOLEAN :
       /\ IF ok THEN \E n \in Names : FetchOk(n)
                ELSE IF path = "api" THEN ApiFail ELSE CliFail
       /\ cur' = [cur EXCEPT !.fail = @ \/ ~ok, !.ok = @ \/ ok]
  \* Restatus (R1): the snapshot takes the status of this reading; the mutant keeps the lock-time one.
  /\ snap' = IF MUTANT = "snapshot_before_fetch" THEN snap ELSE StatusOf(cache')
  /\ runs' = runs + 1
  /\ UNCHANGED <<phase, hist, trendVars>>

EndProducer ==
  /\ phase = "producer"
  /\ phase' = "buy"
  /\ UNCHANGED <<cache, lastReal, runs, cur, hist, trendVars, snap>>

Buy ==
  /\ phase = "buy"
  /\ LET allowed == SnapStatus = "MEASURED"
         truth == cache.real /\ cache.confirmed /\ cache.age <= TTL
     IN cur' = [cur EXCEPT !.buy = IF ~allowed THEN "refused" ELSE IF truth THEN "ok" ELSE "bad",
                           !.snapRead = snap]
  /\ phase' = "sell"
  /\ UNCHANGED <<gateVars, hist, trendVars>>

Sell ==
  /\ phase = "sell"
  /\ cur' = [cur EXCEPT !.sell = IF MUTANT = "sell_waits_for_regime" /\ SnapStatus # "MEASURED"
                                   THEN "refused" ELSE "traded"]
  /\ phase' = "trend"
  /\ UNCHANGED <<gateVars, hist, trendVars>>

IsTightening(a, new) == new = "FALLBACK" \/ (a = "up" /\ new # "up")   \* PT spec :199

Step(raw) ==
  /\ IF raw = active
       THEN active' = active /\ cand' = NONE /\ count' = 0
     ELSE IF IsTightening(active, raw) \/ MUTANT = "loosen_at_once"
       THEN active' = raw /\ cand' = NONE /\ count' = 0
     ELSE LET c == IF cand = raw THEN count + 1 ELSE 1
          IN IF c >= CONFIRM
               THEN active' = raw /\ cand' = NONE /\ count' = 0
               ELSE active' = active /\ cand' = raw /\ count' = c
  /\ lastRaw' = raw
  /\ lastRaw2' = lastRaw
  /\ prevActive' = active

TrendStep ==
  /\ phase = "trend"
  /\ IF SLICE = "trend" THEN \E raw \in States : Step(raw) ELSE UNCHANGED trendVars
  /\ phase' = "tick"
  /\ UNCHANGED <<gateVars, cur, hist>>

Tick ==
  /\ phase = "tick"
  /\ cache' = [cache EXCEPT !.age = IF @ > TTL THEN @ ELSE @ + 1]
  /\ hist' = IF SLICE # "witness" THEN hist
             ELSE IF Len(hist) < 3 THEN Append(hist, cur) ELSE Append(Tail(hist), cur)
  /\ phase' = "producer"
  /\ runs' = 0
  /\ cur' = NewCur
  /\ snap' = StatusOf(cache')      \* the next cycle's lock-time snapshot (regime_snapshot.measure)
  /\ UNCHANGED <<lastReal, trendVars>>

Next == Produce \/ EndProducer \/ Buy \/ Sell \/ TrendStep \/ Tick

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Invariants (section 7.7)                                                *)

\* No buy is sized or allowed from a reading that is not a real, confirmed, current measurement.
BuyNeedsMeasured == cur.buy # "bad"

\* A sell is allowed in every regime status.
SellNeverNeedsRegime == cur.sell # "refused"

\* No path stores an invented reading with status MEASURED.
InventedNeverMeasured == cache.status = "MEASURED" => cache.real

\* During an outage (the stored reading is invented, or an outage followed it) the
\* regime name the cash target is read from is the last MEASURED one (NEUTRAL if none).
TargetHolds == (~cache.real \/ ~cache.confirmed) => cache.name = Carried

\* Tightening takes effect in the same step; a loosening switch only after the new
\* classification persisted CONFIRM (= 2) consecutive steps.
TightenNowLoosenLater ==
  /\ IsTightening(prevActive, lastRaw) => active = lastRaw
  /\ (active # prevActive /\ ~IsTightening(prevActive, active)) => (lastRaw = active /\ lastRaw2 = active)

\* a decision that reads the cycle's snapshot reads the status of the cycle's
\* own fetch, never the lock-time status of the previous run's reading.
SnapshotNotOlderThanFetch == cur.snapRead \in {"none", SnapStatus}

TypeOK ==
  /\ cache.status \in {"NONE", "MEASURED", "STALE", "FALLBACK"}
  /\ cache.name \in Names
  /\ lastReal \in Names \cup {NONE}
  /\ snap \in {"MEASURED", "STALE", "FALLBACK"}
  /\ active \in States /\ cand \in (States \ {"FALLBACK"}) \cup {NONE} /\ count \in 0..(CONFIRM - 1)

-----------------------------------------------------------------------------
(* Witness: two outage cycles, then recovery. Buys refuse, then resume; a  *)
(* sell trades in all three. TLC must report W_outage_recovery violated.   *)
W_outage_recovery ==
  ~ ( /\ Len(hist) = 3
      /\ hist[1].fail /\ ~hist[1].ok /\ hist[1].buy = "refused"
      /\ hist[2].fail /\ ~hist[2].ok /\ hist[2].buy = "refused"
      /\ hist[3].ok /\ ~hist[3].fail /\ hist[3].buy = "ok"
      /\ \A i \in 1..3 : hist[i].sell = "traded" )

=============================================================================
