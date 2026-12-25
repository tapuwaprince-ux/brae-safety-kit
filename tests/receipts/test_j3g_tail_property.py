"""shared round 2: the tail invariant as a property test (review M1/M2 class).

For a valid chain followed by a generated tail (the next record with / without its newline, the next
record truncated at any byte, NUL padding before or after the newline, a replayed earlier record, a
foreign record with a valid hash, a tampered record, garbage, and pairs of these), one append must:

  * refuse with the journal byte-identical, or succeed with a chain that verifies (verify_chain and
    suite independent reference verifier), except after a break before a clean tail, where the
    append goes after it and the break stays reported with the same first error (decision 8);
  * never turn a failing chain into a passing one unless the only defect was bytes that are provably
    not a record (they hold no complete JSON value) or crash padding around the next record;
  * keep every record that chained before (the whole valid prefix, byte for byte, and the next
    record when it was complete and chained, even under padding);
  * add nothing that did not chain before: after the prefix there is only that kept record, the
    recovery record(s) and the caller's record.

The oracle below is written from the definitions, not from the implementation: "a complete JSON
value at the start" uses json.JSONDecoder.raw_decode directly; "chains" recomputes the hash spec.
Every journal lives under a temporary directory inside this test's tmp dir; hypothesis keeps no database.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

UNIT = Path(__file__).resolve().parent
TOOLS = UNIT.parents[1] / "tools"
for p in (str(TOOLS), str(UNIT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import money_hash_chain as mhc  # noqa: E402
from test_j3a_hash_chain_hardening import reference_ok  # noqa: E402

ZERO = "0" * 64
PROP = dict(database=None, deadline=None, max_examples=160,
            suppress_health_check=[HealthCheck.too_slow, HealthCheck.function_scoped_fixture])


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), default=str)


def _h(prev, seq, ts, payload) -> str:
    return hashlib.sha256(f"{prev}|{seq}|{ts}|{_canon(payload)}".encode()).hexdigest()


def _rec(seq, prev, payload, ts=None) -> dict:
    ts = ts or f"2026-12-01T01:00:{seq:02d}Z"
    return {"seq": seq, "ts": ts, "record_type": "P", "prev_hash": prev, "entry_hash": _h(prev, seq, ts, payload),
            "source": "prop", "payload": payload, "handling_state": "x"}


def _line(r: dict) -> bytes:
    return json.dumps(r, separators=(",", ":")).encode()


def _chain(n: int) -> list:
    out, prev = [], ZERO
    for seq in range(n):
        r = _rec(seq, prev, {"marker": "GENESIS"} if seq == 0 else {"i": seq})
        out.append(r)
        prev = r["entry_hash"]
    return out


def _complete_json_at_start(b: bytes) -> bool:
    try:
        t = b.decode("utf-8").lstrip(" \t\r\n\x0b\x0c")
    except UnicodeDecodeError:
        return False
    if not t:
        return False
    try:
        json.JSONDecoder().raw_decode(t)
        return True
    except (ValueError, RecursionError):
        return False


@st.composite
def cases(draw):
    chain = _chain(draw(st.integers(1, 4)))
    head = chain[-1]["entry_hash"]
    nxt = _rec(len(chain), head, {"next": draw(st.integers(0, 9))})
    nb = _line(nxt)
    earlier = _line(draw(st.sampled_from(chain)))
    foreign = _line(_rec(len(chain), "f" * 64, {"foreign": True}))
    tampered = nb.replace(b'"next":', b'"nexx":')
    pieces = {
        "next_nl": nb + b"\n",
        "next_no_nl": nb,
        "next_trunc": nb[: draw(st.integers(1, len(nb) - 1))],
        "next_pad": nb + b"\x00" * draw(st.integers(1, 64)),
        "next_nl_pad": nb + b"\n" + b"\x00" * draw(st.integers(1, 64)),
        "replay": earlier,
        "replay_nl": earlier + b"\n",
        "foreign": foreign,
        "tampered": tampered,
        "garbage": draw(st.binary(min_size=1, max_size=80)),
    }
    kinds = draw(st.lists(st.sampled_from(sorted(pieces)), min_size=1, max_size=2))
    tail = b"".join(pieces[k] for k in kinds)
    prefix = b"".join(_line(r) + b"\n" for r in chain)
    return prefix, tail, nb, head, kinds


@settings(**PROP)
@given(case=cases())
def test_tail_recovery_invariant(tmp_path, case):
    prefix, tail, next_line, head, kinds = case
    with tempfile.TemporaryDirectory(dir=tmp_path) as d:
        j = Path(d) / "money_journal_chain.jsonl"
        assert str(j.resolve()).startswith(str(tmp_path.resolve()) + os.sep)
        before = prefix + tail
        j.write_bytes(before)
        v_before = mhc.verify_chain(path=j)
        ok_before = v_before["ok"] is True
        try:
            mhc.append_money_record("CALLER", {"c": 1}, path=j)
            refused = False
        except mhc.MoneyJournalError:
            refused = True
        after = j.read_bytes()
        if refused:
            assert after == before, kinds
            return
        last_nl = before.rfind(b"\n")
        frag0 = before[last_nl + 1:]
        v_after = mhc.verify_chain(path=j)
        if not ok_before and not frag0:
            # a clean tail after an earlier break: the append goes after it (decision 8) and the
            # break stays exactly as reported: never failing -> passing
            assert v_after["ok"] is False, kinds
            assert v_after["errors"][0] == v_before["errors"][0], kinds
            assert after.startswith(before), kinds
            return
        assert v_after["ok"] is True and reference_ok(after), kinds
        p_end = last_nl + 1  # the journal up to its last newline
        assert after.startswith(before[:p_end]), kinds  # nothing that was there and chained is gone
        frag = before[p_end:]
        core = frag.rstrip(b"\x00")
        rest = [x for x in after[p_end:].split(b"\n") if x]
        kept = bool(core) and _complete_json_at_start(core)
        if kept:  # only a complete next record may be kept, and then it must be, byte for byte
            assert core.decode().strip() == next_line.decode() and rest[0] == core, kinds
            rest = rest[1:]
        elif frag:
            assert not _complete_json_at_start(core), kinds  # quarantined bytes were provably not a record
        # after the prefix (and the kept record): recovery records, then the caller's record, nothing else
        types = [json.loads(x)["record_type"] for x in rest]
        assert types[-1] == "CALLER" and set(types[:-1]) <= {"JOURNAL_RECOVERY"}, (kinds, types)
        if not ok_before:  # healed: the only defect was non-record bytes or padding around the next record
            assert frag and (not _complete_json_at_start(core) or core.decode().strip() == next_line.decode()), kinds


def test_property_oracle_self_check():
    nb = _line(_rec(1, ZERO, {"x": 1}))
    assert _complete_json_at_start(nb) and _complete_json_at_start(b"  7")
    assert not any(_complete_json_at_start(nb[:i]) for i in range(1, len(nb)))
    assert not _complete_json_at_start(b"\x00\x00") and not _complete_json_at_start(b"\xff")
