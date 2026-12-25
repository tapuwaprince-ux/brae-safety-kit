"""shared: torn-tail recovery, quarantine, recovery audit row, genesis rules, refusals.

Defect on 99187164 (reproduced by the suite reviewer, regression repro):
after a torn last line ``append_money_record`` restarted at ``seq=1`` with the
genesis ``prev_hash`` and glued the new row onto the torn bytes, so every later
append extended a broken chain.

Definitions under test (tools/money_hash_chain.py writer block):
  * torn tail = the bytes after the journal's last ``\\n`` when they are not a
    record. They go to ``<journal>.quarantine~`` (fsync first), the journal is
    truncated to the last valid record's newline, a chained JOURNAL_RECOVERY
    record is appended, then the caller's record. seq continues.
  * a complete record that chains but lacks its newline is kept: newline added,
    repair audited (nothing quarantined).
  * a newline-terminated last line that is not a record, more than one damaged
    line, a break before the torn tail, garbage from byte 0, a carriage return in
    the tail: refused (MoneyJournalBroken), journal byte-identical.
  * absent/empty journal: genesis only when the host shows no evidence of booked
    money (suite decision 11); otherwise MoneyJournalMissing ("restore from backup").
  * a crash at every step of a recovery converges on the next append: one event,
    one audit row, no valid record lost.
  * ENOSPC / fsync failure: refused, partial bytes rolled back, journal unchanged.

Every journal lives under this test's tmp dir (asserted); BRAE_SAFETY_JOURNAL_PATH
points there too.
"""
from __future__ import annotations

import base64
import errno
import hashlib
import json
import os
import sys
from pathlib import Path

import pytest

UNIT = Path(__file__).resolve().parent
TOOLS = UNIT.parents[1] / "tools"
for p in (str(TOOLS), str(UNIT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import money_hash_chain as mhc  # noqa: E402
from test_j3a_hash_chain_hardening import reference_ok  # noqa: E402

ZERO = "0" * 64
IS_ROOT = hasattr(os, "geteuid") and os.geteuid() == 0


class _Crash(BaseException):
    """A simulated power cut: not an Exception, so no rollback or refusal handler runs."""


@pytest.fixture
def jpath(tmp_path, monkeypatch):
    j = tmp_path / "data" / "money_journal_chain.jsonl"
    j.parent.mkdir()
    monkeypatch.setenv("BRAE_SAFETY_JOURNAL_PATH", str(j))
    monkeypatch.delenv("BRAE_SAFETY_JOURNAL_LOCK_WAIT_S", raising=False)
    assert str(j.resolve()).startswith(str(tmp_path.resolve()) + os.sep)
    assert mhc._journal_path().resolve() == j.resolve()
    return j


def _seed(j: Path, n: int) -> None:
    for i in range(n):
        mhc.append_money_record("SEED", {"i": i, "amount_usd": 1.0 + i}, source="j3g_seed", path=j)


def _rows(j: Path) -> list:
    return [json.loads(ln) for ln in j.read_text(encoding="utf-8").splitlines() if ln.strip()]


def _qrows(j: Path) -> list:
    q = j.with_name(j.name + ".quarantine~")
    return [json.loads(ln) for ln in q.read_text(encoding="utf-8").splitlines() if ln.strip()] if q.exists() else []


def _assert_chain(j: Path) -> list:
    v = mhc.verify_chain(path=j)
    assert v["ok"] is True, v
    assert reference_ok(j.read_bytes())
    rows = _rows(j)
    assert [r["seq"] for r in rows] == list(range(len(rows)))
    assert sum(1 for r in rows if r["prev_hash"] == ZERO) == 1
    return rows


def _tear(j: Path, cut: bytes) -> bytes:
    """Append ``cut`` (no newline) as if a writer died mid-record; return the clean prefix."""
    good = j.read_bytes()
    assert good.endswith(b"\n")
    with open(j, "ab") as fh:
        fh.write(cut)
    return good


def _half_record(j: Path) -> bytes:
    raw = j.read_bytes()
    last = raw[raw.rfind(b"\n", 0, len(raw) - 1) + 1:]
    return last[: len(last) // 2]


# --------------------------------------------------------------------------- torn tail


def test_repro_d1_torn_tail_seq_continues_and_tail_is_quarantined(jpath):
    _seed(jpath, 2)  # seq 0..2
    cut = _half_record(jpath)
    good = _tear(jpath, cut)
    assert mhc.verify_chain(path=jpath)["fault"] == "malformed_line"
    e = mhc.append_money_record("AFTER_TORN", {"i": 9}, path=jpath)
    # red on 99187164: seq=1, prev_hash=GENESIS, glued onto the torn bytes
    assert e["seq"] == 4 and e["prev_hash"] != ZERO
    rows = _assert_chain(jpath)
    data = jpath.read_bytes()
    assert data.startswith(good)  # no valid record removed or rewritten
    audit = rows[3]
    assert audit["record_type"] == "JOURNAL_RECOVERY" and audit["prev_hash"] == rows[2]["entry_hash"]
    p = audit["payload"]
    assert p["kind"] == "TORN_TAIL_QUARANTINED"
    assert (p["offset"], p["length"], p["sha256"]) == (len(good), len(cut), hashlib.sha256(cut).hexdigest())
    assert p["after_seq"] == 2 and p["after_hash"] == rows[2]["entry_hash"]
    assert p["quarantine_file"] == jpath.name + ".quarantine~"
    assert "bytes_b64" not in json.dumps(audit)  # the torn bytes never enter the journal
    assert data == good + (json.dumps(audit, separators=(",", ":")) + "\n").encode() + \
        (json.dumps(rows[4], separators=(",", ":")) + "\n").encode()
    q = _qrows(jpath)
    assert [r["row"] for r in q] == ["event", "audited"]
    assert base64.b64decode(q[0]["bytes_b64"]) == cut and q[0]["event_id"] == p["event_id"] == q[1]["event_id"]
    assert q[1]["audit_seq"] == 3 and q[1]["audit_entry_hash"] == audit["entry_hash"]
    # the next append is a plain append: no second recovery
    mhc.append_money_record("NEXT", {}, path=jpath)
    assert len(_qrows(jpath)) == 2 and _assert_chain(jpath)[-1]["seq"] == 5


@pytest.mark.parametrize("cut", [b" ", b"   \t", b"\x00\x00\x00\x00", b"{", b'{"seq":3', b"\xff\xfe"])
def test_any_non_record_bytes_after_the_last_newline_are_a_torn_tail(jpath, cut):
    _seed(jpath, 2)
    good = _tear(jpath, cut)
    mhc.append_money_record("X", {}, path=jpath)
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good)
    assert rows[3]["payload"]["kind"] == "TORN_TAIL_QUARANTINED" and rows[3]["payload"]["length"] == len(cut)


def test_complete_record_missing_only_its_newline_is_kept_and_the_repair_audited(jpath):
    _seed(jpath, 3)
    raw = jpath.read_bytes()
    jpath.write_bytes(raw[:-1])  # drop the final "\n": seq 3 is complete, and the verifier counts it
    assert mhc.verify_settled(jpath)["entries"] == 4
    e = mhc.append_money_record("AFTER_NL", {}, path=jpath)
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(raw)  # the record was kept, byte for byte
    assert rows[4]["payload"]["kind"] == "MISSING_NEWLINE_REPAIRED" and rows[4]["payload"]["after_seq"] == 2
    assert rows[4]["payload"]["quarantine_file"] is None and e["seq"] == 5
    q = _qrows(jpath)
    assert [r["row"] for r in q] == ["event", "audited"] and "bytes_b64" not in q[0]


def test_complete_record_that_does_not_chain_is_refused_not_laundered(jpath):
    """Review r1 M1 (round 1 quarantined it and the chain then verified: a broken chain laundered)."""
    _seed(jpath, 3)
    raw = jpath.read_bytes()
    lines = raw.splitlines(keepends=True)
    stale = lines[1].rstrip(b"\n")  # a whole valid record, but its prev_hash is not the tail's hash
    _tear(jpath, stale)
    assert mhc.verify_chain(path=jpath)["fault"] == "prev_hash_mismatch"
    _refused(jpath, mhc.MoneyJournalBroken, match="does not chain")
    assert mhc.verify_chain(path=jpath)["fault"] == "prev_hash_mismatch"  # still reported, never healed


def test_huge_torn_tail_longer_than_any_read_window(jpath):
    _seed(jpath, 2)
    cut = b"x" * (3 * 1024 * 1024 + 7)
    good = _tear(jpath, cut)
    mhc.append_money_record("X", {}, path=jpath)
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good) and rows[3]["payload"]["length"] == len(cut)
    assert base64.b64decode(_qrows(jpath)[0]["bytes_b64"]) == cut


def test_huge_last_valid_record_before_a_torn_tail(jpath):
    _seed(jpath, 1)
    mhc.append_money_record("BIG", {"blob": "y" * 300_000}, path=jpath)
    good = _tear(jpath, b'{"seq":3,"ts":')
    e = mhc.append_money_record("X", {}, path=jpath)
    _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good) and e["seq"] == 4


def test_blank_lines_are_skipped_like_the_reader_does(jpath):
    _seed(jpath, 2)
    with open(jpath, "ab") as fh:
        fh.write(b"\n   \n")
    mhc.append_money_record("X", {}, path=jpath)
    assert mhc.verify_chain(path=jpath)["ok"] is True
    assert [r["seq"] for r in _rows(jpath)] == [0, 1, 2, 3]


# ------------------------------------------------------------------------ refusals


def _refused(jpath: Path, exc_type, **kw) -> None:
    before = jpath.read_bytes() if jpath.exists() else None
    with pytest.raises(exc_type, match=kw.get("match")):
        mhc.append_money_record("REFUSED", {}, path=jpath)
    after = jpath.read_bytes() if jpath.exists() else None
    assert after == before, "a refusal changed the journal"
    assert not jpath.with_name(jpath.name + ".quarantine~").exists()


def test_newline_terminated_damaged_last_line_is_refused(jpath):
    _seed(jpath, 2)
    with open(jpath, "ab") as fh:
        fh.write(b'{"seq":3,"ts":"2026\n')
    _refused(jpath, mhc.MoneyJournalBroken, match="not a torn tail")


def test_more_than_one_damaged_line_is_refused(jpath):
    _seed(jpath, 2)
    with open(jpath, "ab") as fh:
        fh.write(b'{"seq":3,"broken\n{"seq":4,"also')
    _refused(jpath, mhc.MoneyJournalBroken, match="do not verify")


def test_old_bug_glued_line_followed_by_a_restarted_chain_is_refused(jpath):
    """What 99187164 left behind after a torn tail: a glued line, then rows restarting at seq 1."""
    _seed(jpath, 2)
    with open(jpath, "ab") as fh:
        fh.write(b'{"seq":3,"ts":"20')
    restarted = json.dumps({"seq": 1, "ts": "t", "prev_hash": ZERO, "entry_hash": "a" * 64, "payload": {}})
    with open(jpath, "ab") as fh:
        fh.write(restarted.encode() + b"\n")
    _refused(jpath, mhc.MoneyJournalBroken)


@pytest.mark.parametrize("data", [b"garbage without newline", b"\x00" * 64, b"garbage\n", b"\n\n  \n",
                                  b'{"seq":0,"ts":"2026-12-01T00:00:00Z","record_type":"GENESIS","prev'])
def test_no_valid_record_at_all_is_refused(jpath, data):
    jpath.write_bytes(data)
    _refused(jpath, mhc.MoneyJournalBroken)


def test_break_before_the_torn_tail_is_refused_not_laundered(jpath):
    _seed(jpath, 3)
    raw = bytearray(jpath.read_bytes())
    i = raw.index(b'"amount_usd":1.0')
    raw[i + len(b'"amount_usd":1')] = ord("9")  # tamper with seq 1's payload: hash mismatch mid-chain
    jpath.write_bytes(bytes(raw) + b'{"seq":4,"ts"')
    _refused(jpath, mhc.MoneyJournalBroken, match="do not verify")


def test_break_mid_chain_with_a_clean_tail_is_appended_after_and_stays_visible(jpath):
    """Normal path checks the last two records only; the reader still reports the earlier break."""
    _seed(jpath, 3)
    raw = bytearray(jpath.read_bytes())
    i = raw.index(b'"amount_usd":1.0')
    raw[i + len(b'"amount_usd":1')] = ord("9")
    jpath.write_bytes(bytes(raw))
    v0 = mhc.verify_chain(path=jpath)
    mhc.append_money_record("X", {}, path=jpath)
    v1 = mhc.verify_chain(path=jpath)
    assert v0["ok"] is False and v1["ok"] is False and v1["errors"][0] == v0["errors"][0]


def test_tampered_tail_record_is_refused(jpath):
    _seed(jpath, 3)
    raw = jpath.read_bytes().replace(b'"amount_usd":3.0', b'"amount_usd":9.0')
    jpath.write_bytes(raw)
    _refused(jpath, mhc.MoneyJournalBroken, match="last line")


def test_carriage_return_in_tail_is_refused(jpath):
    _seed(jpath, 2)
    with open(jpath, "ab") as fh:
        fh.write(b'abc\rdef')
    _refused(jpath, mhc.MoneyJournalBroken, match="carriage return")


def test_journal_symlink_or_directory_is_refused(jpath, tmp_path):
    target = tmp_path / "real.jsonl"
    _seed(target, 1)
    before = target.read_bytes()
    os.symlink(target, jpath)
    with pytest.raises(mhc.MoneyJournalNotRegularFile, match="symlink"):
        mhc.append_money_record("X", {}, path=jpath)
    assert target.read_bytes() == before
    os.unlink(jpath)
    jpath.mkdir()
    with pytest.raises(mhc.MoneyJournalNotRegularFile, match="directory"):
        mhc.append_money_record("X", {}, path=jpath)
    with pytest.raises(mhc.MoneyJournalNotRegularFile):
        mhc.append_money_record("X", {}, path=Path(""))


def test_quarantine_sidecar_that_is_a_symlink_is_refused(jpath, tmp_path):
    _seed(jpath, 2)
    good = _tear(jpath, b'{"seq')
    os.symlink(tmp_path / "evil", jpath.with_name(jpath.name + ".quarantine~"))
    with pytest.raises(mhc.MoneyJournalNotRegularFile):
        mhc.append_money_record("X", {}, path=jpath)
    assert jpath.read_bytes() == good + b'{"seq'
    assert not (tmp_path / "evil").exists()


# ----------------------------------------------------------------- genesis / S3 evidence


def test_absent_journal_on_new_host_creates_genesis_whole(jpath):
    e = mhc.append_money_record("FIRST", {"x": 1}, path=jpath)
    rows = _assert_chain(jpath)
    assert [r["record_type"] for r in rows] == ["GENESIS", "FIRST"] and e["seq"] == 1
    assert sorted(os.listdir(jpath.parent)) == sorted([jpath.name, jpath.name + ".wlock~"])  # no temp left


@pytest.mark.parametrize("evidence", ["ceremony", "attestation", "backup", "quarantine"])
@pytest.mark.parametrize("state", ["absent", "empty"])
def test_absent_or_empty_journal_on_host_that_booked_money_is_refused(jpath, evidence, state):
    d = jpath.parent
    if evidence == "ceremony":  # a ceremony that carries a journal attestation hash
        (d / "_state" / "write_action_ceremonies" / "crce_apply").mkdir(parents=True)
        (d / "_state" / "write_action_ceremonies" / "crce_apply" / "c1.json").write_text(
            json.dumps({"ceremony_id": "c1", "attestation_chain": ["ab" * 32]}))
    elif evidence == "attestation":  # a day file that attested a verified chain
        (d / "_state" / "observation_attestations").mkdir(parents=True)
        (d / "_state" / "observation_attestations" / "day_3.json").write_text(json.dumps(
            {"attestation_ts": "2026-12-01T06:05:00Z", "hash_chain_integrity": {
                "pass": True, "ok": True, "entry_count": 4, "head_hash": "cd" * 32}}))
    elif evidence == "backup":  # a journal copy whose first line is a valid genesis record
        other = d / "other.jsonl"
        _seed(other, 1)
        (d / (jpath.name + ".bak")).write_bytes(other.read_bytes())
        for n in os.listdir(d):
            if n.startswith("other.jsonl"):
                os.unlink(d / n)
    else:
        (d / (jpath.name + ".quarantine~")).write_text("{}\n")
    if state == "empty":
        jpath.write_bytes(b"")
    with pytest.raises(mhc.MoneyJournalMissing, match="restore the journal from backup"):
        mhc.append_money_record("X", {}, path=jpath)
    assert (jpath.read_bytes() if jpath.exists() else None) == (b"" if state == "empty" else None)


def test_empty_journal_on_new_host_gets_genesis(jpath):
    jpath.write_bytes(b"")
    mhc.append_money_record("FIRST", {}, path=jpath)
    assert [r["seq"] for r in _assert_chain(jpath)] == [0, 1]


def test_crash_while_creating_a_journal_converges(jpath, monkeypatch):
    real_link = os.link

    def crash_link(*a, **k):
        raise _Crash()

    monkeypatch.setattr(mhc.os, "link", crash_link)
    with pytest.raises(_Crash):
        mhc.append_money_record("FIRST", {}, path=jpath)
    monkeypatch.setattr(mhc.os, "link", real_link)
    assert not jpath.exists()
    stale = [n for n in os.listdir(jpath.parent) if ".tmp." in n]
    assert len(stale) == 1  # the crashed writer's temp; it is not evidence of booked money
    mhc.append_money_record("FIRST", {}, path=jpath)
    assert [r["seq"] for r in _assert_chain(jpath)] == [0, 1]
    assert not [n for n in os.listdir(jpath.parent) if ".tmp." in n]


# ----------------------------------------------------------- crash at every recovery step


# Every bounded sync in order (round 2: directory syncs go through _full_sync too):
SYNC_STEPS = ["quarantine_row", "quarantine_dir", "replace_temp", "journal_dir", "confirm_row", "caller_record"]


@pytest.mark.parametrize("when", ["before_sync", "after_sync"])
@pytest.mark.parametrize("step", range(len(SYNC_STEPS)), ids=SYNC_STEPS)
def test_crash_at_each_recovery_step_converges(jpath, monkeypatch, step, when):
    _seed(jpath, 2)
    cut = _half_record(jpath)
    good = _tear(jpath, cut)
    real = mhc._full_sync
    calls = {"n": 0}

    def crashing(fd, *args):
        k = calls["n"]
        calls["n"] += 1
        if k == step:
            if when == "after_sync":
                real(fd, *args)
            raise _Crash()
        return real(fd, *args)

    monkeypatch.setattr(mhc, "_full_sync", crashing)
    with pytest.raises(_Crash):
        mhc.append_money_record("CRASHED", {"n": 1}, path=jpath)
    monkeypatch.setattr(mhc, "_full_sync", real)

    e = mhc.append_money_record("NEXT", {"n": 2}, path=jpath)
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good)  # no valid record lost
    audits = [r for r in rows if r["record_type"] == "JOURNAL_RECOVERY"]
    assert len(audits) == 1, audits  # no duplicated audit
    q = _qrows(jpath)
    events = [r for r in q if r["row"] == "event"]
    assert len(events) == 1 and events[0]["event_id"] == audits[0]["payload"]["event_id"]
    assert [r["event_id"] for r in q if r["row"] == "audited"] == [events[0]["event_id"]]
    assert mhc.writer_events_summary(jpath)["quarantine_unconfirmed"] == 0
    # steps 0-2 crashed before the replaced journal (holding the audit record) existed: the next
    # append wrote it (resumed); steps 3-5 crashed after it: the next append confirmed or appended.
    assert audits[0]["payload"]["resumed_after_crash"] is (step in (0, 1, 2))
    crashed = [r for r in rows if r["record_type"] == "CRASHED"]
    assert len(crashed) == (1 if step == 5 else 0)
    assert rows[-1]["record_type"] == "NEXT" and e["seq"] == rows[-1]["seq"]


# ------------------------------------------------------------- disk full / fsync failure


def _enospc_after(n_ok_calls: int, monkeypatch):
    real = mhc._write_all
    calls = {"n": 0}

    def flaky(fd, data):
        k = calls["n"]
        calls["n"] += 1
        if k >= n_ok_calls:
            os.write(fd, data[: max(1, len(data) // 2)])  # a partial write, then the disk is full
            raise OSError(errno.ENOSPC, "No space left on device")
        return real(fd, data)

    monkeypatch.setattr(mhc, "_write_all", flaky)
    return real


def test_disk_full_during_append_leaves_journal_unchanged(jpath, monkeypatch):
    _seed(jpath, 2)
    before = jpath.read_bytes()
    real = _enospc_after(0, monkeypatch)
    with pytest.raises(mhc.MoneyJournalWriteError, match="rolled back=True"):
        mhc.append_money_record("X", {}, path=jpath)
    assert jpath.read_bytes() == before
    monkeypatch.setattr(mhc, "_write_all", real)
    mhc.append_money_record("X", {}, path=jpath)
    _assert_chain(jpath)


def test_disk_full_during_quarantine_leaves_journal_and_quarantine_unchanged(jpath, monkeypatch):
    _seed(jpath, 2)
    good = _tear(jpath, b'{"seq":3,"t')
    torn = jpath.read_bytes()
    real = _enospc_after(0, monkeypatch)
    with pytest.raises(mhc.MoneyJournalWriteError):
        mhc.append_money_record("X", {}, path=jpath)
    assert jpath.read_bytes() == torn
    q = jpath.with_name(jpath.name + ".quarantine~")
    assert (q.read_bytes() if q.exists() else b"") == b""  # no partial quarantine row left
    monkeypatch.setattr(mhc, "_write_all", real)
    mhc.append_money_record("X", {}, path=jpath)
    _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good) and len([r for r in _qrows(jpath) if r["row"] == "event"]) == 1


def test_fsync_failure_after_a_complete_write_is_rolled_back(jpath, monkeypatch):
    _seed(jpath, 2)
    before = jpath.read_bytes()
    real = mhc._full_sync
    calls = {"n": 0}

    def failing(fd, *args):
        calls["n"] += 1
        if calls["n"] == 1:
            raise OSError(errno.EIO, "I/O error")
        return real(fd, *args)

    monkeypatch.setattr(mhc, "_full_sync", failing)
    with pytest.raises(mhc.MoneyJournalWriteError):
        mhc.append_money_record("X", {}, path=jpath)
    assert jpath.read_bytes() == before


def test_clock_going_backwards_does_not_matter_seq_orders(jpath, monkeypatch):
    _seed(jpath, 2)
    monkeypatch.setattr(mhc, "_now_iso", lambda: "1999-01-01T00:00:00Z")
    e = mhc.append_money_record("PAST", {}, path=jpath)
    assert e["seq"] == 3 and e["ts"] == "1999-01-01T00:00:00Z"
    _assert_chain(jpath)


def test_reader_holding_the_journal_open_across_a_recovery_sees_old_or_new_never_a_mix(jpath):
    _seed(jpath, 2)
    good = _tear(jpath, b'{"seq":3,"ts":"x')
    torn = jpath.read_bytes()
    mode = os.stat(jpath).st_mode
    ino = os.stat(jpath).st_ino
    # unbuffered, so the reader really is part-way through the file when the recovery runs
    with open(jpath, "rb", buffering=0) as reader:
        head = reader.read(10)
        mhc.append_money_record("X", {}, path=jpath)
        rest = reader.read()
    seen = head + rest
    assert seen == torn  # the whole old file: never old bytes followed by new ones
    now = jpath.read_bytes()
    assert now.startswith(good) and now != torn
    assert os.stat(jpath).st_ino != ino and os.stat(jpath).st_mode == mode  # replaced, permissions kept
    _assert_chain(jpath)


def test_unlocked_writer_appending_during_recovery_is_quarantined_not_lost(jpath, monkeypatch):
    """Mixed-version deploy window: an old-code writer (no lock) appends to the old inode."""
    _seed(jpath, 2)
    good = _tear(jpath, b'{"seq":3,"ts":"x')
    real_replace = os.replace
    sneaked = b'{"seq":1,"ts":"t","prev_hash":"' + b"0" * 64 + b'"}\n'

    calls = {"n": 0}

    def sneak_then_replace(src, dst):
        # after the writer's size check: what an unlocked writer holding the old inode would do
        with open(jpath, "ab") as old:  # still the old inode until the rename below
            old.write(sneaked)
        calls["n"] += 1
        real_replace(src, dst)

    monkeypatch.setattr(mhc.os, "replace", sneak_then_replace)
    with pytest.raises(mhc.MoneyJournalBroken, match="unlocked writer"):
        mhc.append_money_record("X", {}, path=jpath)
    monkeypatch.setattr(mhc.os, "replace", real_replace)
    assert calls["n"] == 1
    events = [r for r in _qrows(jpath) if r["row"] == "event"]
    assert [e["kind"] for e in events] == ["TORN_TAIL_QUARANTINED", "UNLOCKED_APPEND_QUARANTINED"]
    assert base64.b64decode(events[1]["bytes_b64"]) == sneaked
    assert mhc.verify_chain(path=jpath)["ok"] is True  # the journal itself stayed a valid chain
    mhc.append_money_record("X", {}, path=jpath)  # the next append records the second event in the chain
    rows = _assert_chain(jpath)
    assert jpath.read_bytes().startswith(good)
    assert [r["payload"]["kind"] for r in rows if r["record_type"] == "JOURNAL_RECOVERY"] == \
        ["TORN_TAIL_QUARANTINED", "UNLOCKED_APPEND_QUARANTINED"]
    assert mhc.writer_events_summary(jpath)["quarantine_unconfirmed"] == 0
