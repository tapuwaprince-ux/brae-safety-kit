----------------------------- MODULE WriterFence -----------------------------
(***************************************************************************)
(* Model writer fence (formal specification; module, suite).  *)
(*                                                                         *)
(* Two hosts never share a file system, so no lock fences them. Three      *)
(* independent layers do, and this model says which invariant each gives:  *)
(*                                                                         *)
(*   L1 signer      the signer's IP allow-list names one host  -> SignerSafe *)
(*   L2 lease       WRITER_CLAIMED / WRITER_RELEASED rows in each host's    *)
(*                  own journal; arm refuses unless the newest writer row   *)
(*                  is a claim by this host     -> LeaseSafe (no stale      *)
(*                  restore), ReleasedNeverArms, LeaseNoDoubleSign          *)
(*   L3 accounting  model INV-6: every wallet transaction matches an     *)
(*                  attempt in this host's journal before any arm           *)
(*                                                  -> SplitBrainBounded    *)
(*   always         ArmedHere, EpochMonotonic, IdIsNotName (host identity   *)
(*                  is the random HOST_ID, never the hostname)              *)
(*   L1 + L3        NoDoubleSign even with stale restores                   *)
(*                                                                         *)
(* Environment: two hosts with separate journals; release, claim, arm and  *)
(* sign in any order; a backup of either host restored on either host,     *)
(* current or stale (a stale restore loses part of the host's own          *)
(* history); the allow-list moved by the ceremony, set to reject-all, or   *)
(* left on the wrong host; a foreign transaction finalised; the two hosts  *)
(* share one hostname; a crash at every step (a crash drops the in-memory  *)
(* arm grant; a torn journal append is the append not happening, because   *)
(* the reader ignores an unsealed or sealed torn row).                     *)
(*                                                                         *)
(* A host holds at most one armed attempt (grant) at a time; a grant is    *)
(* spent by the signer call (accepted or refused) or lost in a crash or a  *)
(* restore (the units are stopped for a restore). Release refuses while    *)
(* the host holds an armed attempt (README, divergence D1). Backups: Copy  *)
(* moves one host's current data to the other; Backup archives a snapshot *)
(* of either host at any time and Restore installs it later on either     *)
(* host, so any earlier state can come back.                               *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS MaxEpoch,    \* epochs a claim may reach
          MaxTx,       \* attempt / transaction ids available
          L1, L2, L3,  \* which layers are in force
          MUTANT       \* "none" or the name of one mutant

Hosts == {"mac", "box"}
Genesis == "mac"                              \* the first claim (epoch 1) is on the Mac
HostId == [h \in Hosts |-> "id_" \o h]       \* <root>/HOST_ID: random, distinct
HostName == [h \in Hosts |-> "brae"]         \* two hosts with one hostname
Ext == "ext"                                  \* signer of a foreign transaction
MaxRows == 2 * MaxEpoch
Other(h) == CHOOSE o \in Hosts : o # h

\* Writer identity: the HOST_ID, or the hostname under mutant host_id_is_hostname (fact 7).
Id(h) == IF MUTANT = "host_id_is_hostname" THEN HostName[h] ELSE HostId[h]

NoGrant == [on |-> FALSE, id |-> 0, ep |-> 0, view |-> {}]
NoArm == [on |-> FALSE, id |-> "", by |-> "nobody"]
NoSnap == [w |-> <<>>, a |-> {}, arm |-> NoArm, taken |-> FALSE]

VARIABLES
  jw,        \* jw[h]: writer rows in h's journal (k, ep, id, to, by); by is a ghost: who really wrote it
  ja,        \* ja[h]: attempt ids recorded (ATTEMPT_ARMED) in h's journal
  arm,       \* arm[h]: h's banking arm record (on, id = host_id stamped, by = ghost: ceremony host)
  grant,     \* grant[h]: the in-memory armed attempt (id, writer epoch, journal view at arm time)
  allow,     \* the signer's IP allow-list
  chain,     \* finalised transactions (id, by = signer identity, ep, view, seq)
  old,       \* the archived backup: a snapshot of either host's data taken at any earlier time
  nextId,
  stale,     \* ghost: some restore lost part of the restored host's own history
  unacct     \* ghost: some host armed while a finalised transaction was missing from its journal

vars == <<jw, ja, arm, grant, allow, chain, old, nextId, stale, unacct>>

-----------------------------------------------------------------------------
Last(s) == s[Len(s)]
MaxEp(s) == IF s = <<>> THEN 0
            ELSE LET E == {s[i].ep : i \in 1..Len(s)} IN CHOOSE e \in E : \A f \in E : f <= e
IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s

\* L2: the lease check. The newest writer row in this host's journal is a claim by this host.
Holds(h) == jw[h] # <<>> /\ Last(jw[h]).k = "C" /\ Last(jw[h]).id = Id(h)
WriterEpoch(h) == IF Holds(h) THEN Last(jw[h]).ep ELSE 0

\* Arm state is host-bound: the arm record's host_id must be this host.
Effective(h) == arm[h].on /\ (arm[h].id = Id(h) \/ MUTANT = "arm_state_travels")

\* L1: the signer accepts a call from h.
Accepts(h) == IF L1 THEN h \in allow ELSE TRUE

Accounted(h) == \A t \in chain : t.id \in ja[h]

LeaseGate(h) == ~L2 \/ MUTANT = "arm_ignores_lease" \/ Holds(h)
AcctGate(h) == ~L3 \/ MUTANT = "accounting_skipped" \/ Accounted(h)

\* Installing snapshot (w, a, armrec) on host h. HOST_ID is not part of the data copy.
\* Stale: h loses part of its own journal (writer rows or attempts).
Install(h, w, a, armrec) ==
  /\ jw' = [jw EXCEPT ![h] = w]
  /\ ja' = [ja EXCEPT ![h] = a]
  /\ arm' = [arm EXCEPT ![h] = armrec]
  /\ grant' = [grant EXCEPT ![h] = NoGrant]          \* units are stopped for a restore
  /\ stale' = (stale \/ ~IsPrefix(jw[h], w) \/ ~(ja[h] \subseteq a))

-----------------------------------------------------------------------------
Init ==
  /\ jw = [h \in Hosts |-> <<>>]
  /\ ja = [h \in Hosts |-> {}]
  /\ arm = [h \in Hosts |-> NoArm]
  /\ grant = [h \in Hosts |-> NoGrant]
  /\ allow = {Genesis}
  /\ chain = {}
  /\ old = NoSnap
  /\ nextId = 1
  /\ stale = FALSE
  /\ unacct = FALSE

\* claim ceremony: genesis on an empty journal (Mac only), or the newest row is a release naming this host
Claim(h) ==
  LET s == jw[h]
      ok == \/ s = <<>> /\ h = Genesis
            \/ s # <<>> /\ Last(s).k = "R"
                        /\ (Last(s).to = Id(h) \/ MUTANT = "release_without_successor")
            \/ MUTANT = "claim_without_release" /\ s # <<>> /\ ~Holds(h)
      e == IF MUTANT = "epoch_constant" THEN 1 ELSE MaxEp(s) + 1
  IN /\ ok
     /\ MaxEp(s) + 1 <= MaxEpoch
     /\ Len(s) < MaxRows
     /\ jw' = [jw EXCEPT ![h] = Append(s, [k |-> "C", ep |-> e, id |-> Id(h), to |-> "", by |-> h])]
     /\ UNCHANGED <<ja, arm, grant, allow, chain, old, nextId, stale, unacct>>

\* release ceremony: only the holder, only with no open attempt; names the successor
Release(h) ==
  /\ Holds(h)
  /\ ~grant[h].on
  /\ Len(jw[h]) < MaxRows
  /\ jw' = [jw EXCEPT ![h] = Append(@, [k |-> "R", ep |-> Last(jw[h]).ep, id |-> Id(h),
                                         to |-> Id(Other(h)), by |-> h])]
  /\ UNCHANGED <<ja, arm, grant, allow, chain, old, nextId, stale, unacct>>

\* owner arm ceremony on a TTY of host h (disarm only removes behaviours, so it is not modelled)
ArmOn(h) ==
  /\ ~(arm[h].on /\ arm[h].by = h)
  /\ arm' = [arm EXCEPT ![h] = [on |-> TRUE, id |-> Id(h), by |-> h]]
  /\ UNCHANGED <<jw, ja, grant, allow, chain, old, nextId, stale, unacct>>

\* intent_lifecycle.arm: ATTEMPT_ARMED written, stamped with the writer epoch
Arm(h) ==
  /\ Effective(h)
  /\ LeaseGate(h)
  /\ AcctGate(h)
  /\ ~grant[h].on
  /\ nextId <= MaxTx
  /\ grant' = [grant EXCEPT ![h] = [on |-> TRUE, id |-> nextId, ep |-> WriterEpoch(h), view |-> ja[h]]]
  /\ ja' = [ja EXCEPT ![h] = @ \cup {nextId}]
  /\ nextId' = nextId + 1
  /\ unacct' = (unacct \/ ~Accounted(h))
  /\ UNCHANGED <<jw, arm, allow, chain, old, stale>>

\* the signer call; the signer's allow-list decides whether it lands. Either way the grant is spent.
Sign(h) ==
  /\ grant[h].on
  /\ IF Accepts(h)
       THEN chain' = chain \cup {[id |-> grant[h].id, by |-> h, ep |-> grant[h].ep,
                                  view |-> grant[h].view, seq |-> Cardinality(chain) + 1]}
       ELSE UNCHANGED chain
  /\ grant' = [grant EXCEPT ![h] = NoGrant]
  /\ UNCHANGED <<jw, ja, arm, allow, old, nextId, stale, unacct>>

\* a crash drops the in-memory grant; the resolver later closes the open attempt
Crash(h) ==
  /\ grant[h].on
  /\ grant' = [grant EXCEPT ![h] = NoGrant]
  /\ UNCHANGED <<jw, ja, arm, allow, chain, old, nextId, stale, unacct>>

\* a transaction from the same wallet that neither host signed
Foreign ==
  /\ nextId <= MaxTx
  /\ chain' = chain \cup {[id |-> nextId, by |-> Ext, ep |-> 0, view |-> {}, seq |-> Cardinality(chain) + 1]}
  /\ nextId' = nextId + 1
  /\ UNCHANGED <<jw, ja, arm, grant, allow, old, stale, unacct>>

\* owner moves the allow-list in the ceremony: to a host whose newest row is a release naming it
MoveAllow(h) ==
  /\ L1
  /\ jw[h] # <<>> /\ Last(jw[h]).k = "R" /\ Last(jw[h]).to = Id(h)
  /\ allow' = IF MUTANT = "allowlist_two_hosts" THEN allow \cup {h} ELSE {h}
  /\ allow' # allow
  /\ UNCHANGED <<jw, ja, arm, grant, chain, old, nextId, stale, unacct>>

\* remote halt rung 1: the signer rejects everything
RejectAll ==
  /\ L1
  /\ allow # {}
  /\ allow' = {}
  /\ UNCHANGED <<jw, ja, arm, grant, chain, old, nextId, stale, unacct>>

\* a copy of src's current data onto dst (the cutover's final backup and restore)
Copy(src, dst) ==
  /\ src # dst
  /\ Install(dst, jw[src], ja[src], arm[src])
  /\ UNCHANGED <<allow, chain, old, nextId, unacct>>

\* archive a backup of h now (it may be restored at any later time)
Backup(h) ==
  /\ old' = [w |-> jw[h], a |-> ja[h], arm |-> arm[h], taken |-> TRUE]
  /\ old' # old
  /\ UNCHANGED <<jw, ja, arm, grant, allow, chain, nextId, stale, unacct>>

\* restore the archived backup onto h: current or stale
Restore(h) ==
  /\ old.taken
  /\ Install(h, old.w, old.a, old.arm)
  /\ UNCHANGED <<allow, chain, old, nextId, unacct>>

Next ==
  \/ \E h \in Hosts :
       \/ Claim(h) \/ Release(h) \/ ArmOn(h) \/ Arm(h) \/ Sign(h) \/ Crash(h)
       \/ MoveAllow(h) \/ Backup(h) \/ Restore(h) \/ Copy(Other(h), h)
  \/ Foreign
  \/ RejectAll

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
TypeOK ==
  /\ nextId \in 1..(MaxTx + 1)
  /\ allow \subseteq Hosts
  /\ \A h \in Hosts : Len(jw[h]) <= MaxRows /\ ja[h] \subseteq 1..MaxTx

\* L1: at most one host's signer call can succeed in any state
SignerSafe == Cardinality({h \in Hosts : Accepts(h)}) <= 1

\* L2, with no stale restore: at most one host holds a lease-checked arm
LeaseSafe == ~stale => Cardinality({h \in Hosts : grant[h].on}) <= 1

\* L2: a host whose newest writer row is its own release never arms
ReleasedNeverArms ==
  \A h \in Hosts : grant[h].on => ~(jw[h] # <<>> /\ Last(jw[h]).k = "R" /\ Last(jw[h]).by = h)

\* L3 alone: once a transaction is finalised that this host's journal does not account for, it arms nothing
SplitBrainBounded == ~unacct

\* A host is armed only by a ceremony run on that host
ArmedHere == \A h \in Hosts : Effective(h) => arm[h].by = h

\* Claims in any one journal have strictly rising epochs
EpochMonotonic ==
  \A h \in Hosts : \A i, j \in 1..Len(jw[h]) :
    (i < j /\ jw[h][i].k = "C" /\ jw[h][j].k = "C") => jw[h][i].ep < jw[h][j].ep

\* Two hosts with one hostname are still two writers: a host passes the lease only on its own claim
IdIsNotName == \A h \in Hosts : Holds(h) => Last(jw[h]).by = h

\* Split brain: a host signed after another host's transaction without that transaction in its view
DoubleSign ==
  \E t1, t2 \in chain : /\ t1.by \in Hosts /\ t2.by \in Hosts /\ t1.by # t2.by
                        /\ t1.seq < t2.seq /\ t1.id \notin t2.view
NoDoubleSign == ~DoubleSign
LeaseNoDoubleSign == ~stale => NoDoubleSign

\* At most one signer per epoch, among the hosts' finalised transactions
OneSignerPerEpoch ==
  \A t1, t2 \in chain : (t1.by \in Hosts /\ t2.by \in Hosts /\ t1.ep = t2.ep) => t1.by = t2.by

-----------------------------------------------------------------------------
\* Witnesses: each is violated exactly when its scenario is reachable.

\* full cutover: the Mac signed at epoch 1, the box signed at epoch 2, no stale restore
W_cutover == ~(~stale /\ (\E t \in chain : t.by = "mac" /\ t.ep = 1)
                      /\ (\E t \in chain : t.by = "box" /\ t.ep = 2))

\* full rollback: the box signed at epoch 2, then the Mac signed again at epoch 3
W_rollback == ~(~stale /\ (\E t \in chain : t.by = "box" /\ t.ep = 2)
                       /\ (\E t \in chain : t.by = "mac" /\ t.ep = 3))

\* stale restore with all three layers: a restored host passes its stale lease and arms at an
\* older epoch while the other host holds the newer claim. Reachable in the full config, where
\* NoDoubleSign still holds: L1 refuses its signer call, L3 refuses it after the live host transacts.
W_stale_restore == ~(stale /\ \E h \in Hosts : grant[h].on /\ Holds(Other(h))
                                            /\ grant[h].ep < WriterEpoch(Other(h)))

\* stale restore, L1 removed: two hosts both sign in split brain
W_stale_two_signers == ~(stale /\ DoubleSign)

\* L3's gap: before the live host's first transaction, two hosts can both arm and sign
W_l3_window == ~(~stale /\ DoubleSign)
=============================================================================
