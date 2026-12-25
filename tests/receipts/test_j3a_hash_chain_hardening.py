"""shared part B: the hash-chain reader never raises and the CLI never tracebacks.

Review code review (head cebc991c), fixed at r2:
  M1  ``jpath.is_file()`` sat outside the ``OSError`` handler in ``verify_chain`` and
      the CLI path: a journal under an unreadable directory, or a name longer than
      the filesystem allows, raised; the CLI printed a traceback, no JSON, exit 1
      (the chain-FAIL code) instead of 3.
  S1  ``"seq": Infinity`` -> ``OverflowError`` escaped the seq handler (traceback, exit 1).
      Swept for the same class: NaN / 1e999 seq, a lone surrogate in ``ts``, a JSON
      line nested past the recursion limit, an over-long integer literal.
  S2  ``--path ""`` silently fell through to the default journal and could exit 0.
  D1  a directory at the journal path was reported as ``journal_missing``.
  D2  an empty journal came back with ``errors: []`` on the operator surface.
  D4  an empty snapshot (file created, first line not yet written) skipped the settle.
  +   writing the verdict to a closed stdout tracebacked; the attestation block could
      raise on a malformed verifier result.

Property tests (hypothesis, database disabled so nothing is written): for arbitrary
bytes or a mutated valid chain as the journal, ``verify_chain`` / ``verify_settled`` /
``chain_status`` never raise and say ``ok`` exactly when an independent reference
verifier (the hash spec, written out below) says the chain verifies; and for argv
drawn from the accepted grammar (plus its usage-error forms) the CLI never
tracebacks, prints exactly one JSON object unless it is a usage error, and exits
only 0/1/2/3, with 0 only for a chain that verifies.

Every journal lives under this test's tmp dir (asserted before use).
"""
from __future__ import annotations

import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

TOOLS = Path(__file__).resolve().parents[2] / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import money_hash_chain as mhc  # noqa: E402

SCRIPT = TOOLS / "money_hash_chain.py"
ZERO = "0" * 64
IS_ROOT = hasattr(os, "geteuid") and os.geteuid() == 0
PROP = dict(database=None, deadline=None, suppress_health_check=[HealthCheck.too_slow])


# ------------------------------------------------------------ spec + oracle
def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), default=str)


def _h(prev: str, seq: int, ts: str, payload: dict) -> str:
    return hashlib.sha256(f"{prev}|{seq}|{ts}|{_canon(payload)}".encode()).hexdigest()


def _rows(payloads: list[dict]) -> list[str]:
    out, prev = [], ZERO
    for seq, payload in enumerate([{"marker": "GENESIS"}] + payloads):
        ts = f"2026-12-01T00:{seq // 60:02d}:{seq % 60:02d}Z"
        h = _h(prev, seq, ts, payload)
        out.append(json.dumps({"seq": seq, "ts": ts, "record_type": "T", "prev_hash": prev,
                               "entry_hash": h, "source": "t", "payload": payload},
                              separators=(",", ":")))
        prev = h
    return out


def _bytes(lines: list[str]) -> bytes:
    return ("\n".join(lines) + "\n").encode()


def reference_ok(data: bytes) -> bool:
    """Independent reading of the chain spec: does this journal verify head to tail?"""
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return False
    expected, count = ZERO, 0
    for raw in io.TextIOWrapper(io.BytesIO(data), encoding="utf-8"):
        line = raw.strip()
        if not line:
            continue
        try:
            e = json.loads(line)
            if not isinstance(e, dict):
                return False
            seq = int(e.get("seq", -1))
            prev = str(e.get("prev_hash") or "")
            if prev != expected:
                return False
            payload = e.get("payload") if isinstance(e.get("payload"), dict) else {}
            claimed = str(e.get("entry_hash") or "")
            if _h(prev, seq, str(e.get("ts") or ""), payload) != claimed:
                return False
        except Exception:  # noqa: BLE001  (anything unparseable is not a verifying chain)
            return False
        expected = claimed
        count += 1
    return count > 0


def _inside(root: Path, p: Path) -> None:
    rp, rt = Path(os.path.realpath(p)), Path(os.path.realpath(root))
    assert rp == rt or rt in rp.parents, f"{rp} escapes test tmp dir {rt}"


def _cli(args: list[str], journal: Path, root: Path, *, env_journal: Path | None = None):
    _inside(root, journal)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
               BRAE_SAFETY_JOURNAL_PATH=str(env_journal or journal))
    return subprocess.run([sys.executable, "-B", str(SCRIPT), *args], env=env, capture_output=True,
                          text=True, timeout=60, cwd=str(root))


def _one_json(stdout: str) -> dict:
    obj = json.loads(stdout)  # raises if stdout is not exactly one JSON document
    assert isinstance(obj, dict)
    return obj


def _no_traceback(proc) -> None:
    assert "Traceback" not in proc.stderr, proc.stderr[-800:]


# ------------------------------------------------------------------- M1
@pytest.mark.skipif(IS_ROOT, reason="root ignores directory modes")
def test_m1_unreadable_parent_directory(tmp_path):
    locked = tmp_path / "locked"
    j = locked / "money_journal_chain.jsonl"
    locked.mkdir()
    j.write_bytes(_bytes(_rows([{"a": 1}])))
    locked.chmod(0)
    try:
        for fn in (mhc.verify_chain, mhc.verify_settled):
            v = fn(path=j)  # cebc991c/dab44116: PermissionError escapes
            assert v["ok"] is False and v["fault"] == mhc.FAULT_UNREADABLE, v
        st_ = mhc.chain_status(path=j)
        assert st_["integrity"] == "FAIL" and st_["errors"]
        proc = _cli(["--verify-only"], j, tmp_path)
        _no_traceback(proc)
        assert proc.returncode == 3, (proc.returncode, proc.stderr[-400:])
        out = _one_json(proc.stdout)
        assert out["ok"] is False and out["fault"] == mhc.FAULT_UNREADABLE
    finally:
        locked.chmod(0o700)


def test_m1_name_too_long(tmp_path):
    j = tmp_path / ("x" * 400 + ".jsonl")
    for fn in (mhc.verify_chain, mhc.verify_settled):
        v = fn(path=j)
        assert v["ok"] is False and v["fault"] in (mhc.FAULT_UNREADABLE, mhc.FAULT_MISSING), v
    proc = _cli(["--verify-only"], j, tmp_path)
    _no_traceback(proc)
    assert proc.returncode == 3
    _one_json(proc.stdout)


# ---------------------------------------------------- S1 + the same class
def _with_line(tmp_path: Path, bad: str) -> Path:
    j = tmp_path / "j" / "money_journal_chain.jsonl"
    j.parent.mkdir(parents=True, exist_ok=True)
    j.write_bytes(_bytes(_rows([{"a": 1}]) + [bad]))
    return j


BAD_LINES = [
    pytest.param('{"seq": Infinity, "prev_hash": "x"}', id="seq-inf"),
    pytest.param('{"seq": -Infinity}', id="seq-neg-inf"),
    pytest.param('{"seq": NaN}', id="seq-nan"),
    pytest.param('{"seq": 1e999}', id="seq-1e999"),
    pytest.param('{"seq": 1, "ts": "\\ud800", "prev_hash": "PREV"}', id="lone-surrogate-ts"),
    pytest.param("[" * 100000 + "]" * 100000, id="deep-nesting"),
    pytest.param('{"seq": ' + "9" * 5000 + "}", id="int-literal-too-long"),
    pytest.param('{"seq": {"a": 1}}', id="seq-object"),
]


@pytest.mark.parametrize("bad", BAD_LINES)
def test_s1_malformed_rows_never_raise(tmp_path, bad):
    if "PREV" in bad:  # make prev match so the hash step (which encodes ts) is reached
        prev = json.loads(_rows([{"a": 1}])[-1])["entry_hash"]
        bad = bad.replace("PREV", prev)
    j = _with_line(tmp_path, bad)
    for fn in (mhc.verify_chain, mhc.verify_settled):
        v = fn(path=j)
        assert v["ok"] is False and v["fault"] == mhc.FAULT_MALFORMED, v
    assert mhc.chain_status(path=j)["integrity"] == "FAIL"
    proc = _cli(["--verify-only"], j, tmp_path)
    _no_traceback(proc)
    assert proc.returncode == 3 and _one_json(proc.stdout)["ok"] is False


# ------------------------------------------------------------------- S2
@pytest.mark.parametrize("args", [["--verify-only", "--path", ""], ["--verify-only", "--path="],
                                  ["verify", "--path", "   "], ["--verify-only", "--path", "\t"]])
def test_s2_explicit_empty_path_is_usage_error(tmp_path, args):
    good = tmp_path / "env" / "money_journal_chain.jsonl"
    good.parent.mkdir()
    good.write_bytes(_bytes(_rows([{"a": 1}])))
    proc = _cli(args, good, tmp_path, env_journal=good)
    _no_traceback(proc)
    assert proc.returncode == 2, (args, proc.returncode, proc.stdout[:200])  # dab44116: 0 via default
    assert proc.stdout.strip() == ""


# ------------------------------------------------------------ D1, D2, D4
def test_d1_directory_is_unreadable_not_missing(tmp_path):
    j = tmp_path / "money_journal_chain.jsonl"
    j.mkdir()
    for fn in (mhc.verify_chain, mhc.verify_settled):
        v = fn(path=j)
        assert v["ok"] is False and v["fault"] == mhc.FAULT_UNREADABLE, v
    proc = _cli(["--verify-only"], j, tmp_path)
    assert proc.returncode == 3 and _one_json(proc.stdout)["fault"] == mhc.FAULT_UNREADABLE


def test_d2_empty_journal_names_its_error_on_the_surface(tmp_path):
    j = tmp_path / "money_journal_chain.jsonl"
    j.write_bytes(b"")
    st_ = mhc.chain_status(path=j)
    assert st_["integrity"] == "FAIL" and st_["fault"] == mhc.FAULT_EMPTY
    assert st_["errors"], st_


def test_d4_empty_snapshot_gets_the_settle(tmp_path):
    j = tmp_path / "money_journal_chain.jsonl"
    j.write_bytes(b"")  # open("a") created the file; the genesis line is not written yet
    payload = _bytes(_rows([{"a": 1}]))

    def writer():
        time.sleep(mhc.SNAPSHOT_SETTLE_SLEEP_S * 0.4)
        with open(j, "ab") as fh:
            fh.write(payload)

    t = threading.Thread(target=writer)
    t.start()
    v = mhc.verify_settled(path=j)
    t.join()
    assert v["ok"] is True, v  # dab44116: journal_empty without retrying


def test_d3_settle_window_is_what_the_comment_says():
    # N reads, N-1 sleeps: the longest wait is (tries - 1) * sleep, stated as one constant
    assert mhc.SNAPSHOT_SETTLE_MAX_WAIT_S == pytest.approx(
        (mhc.SNAPSHOT_SETTLE_TRIES - 1) * mhc.SNAPSHOT_SETTLE_SLEEP_S)


# -------------------------------------------------- output + attestation
class _ClosedOut(io.StringIO):
    def write(self, *_a, **_k):
        raise BrokenPipeError(32, "Broken pipe")


def test_cli_closed_stdout_exits_3_without_traceback(tmp_path, monkeypatch):
    j = tmp_path / "money_journal_chain.jsonl"
    j.write_bytes(_bytes(_rows([{"a": 1}])))
    monkeypatch.setattr(sys, "stdout", _ClosedOut())
    assert mhc.main(["--verify-only", "--path", str(j)]) == mhc.EXIT_UNREADABLE


# --------------------------------------------------------------- properties
payloads = st.lists(st.dictionaries(st.text(min_size=1, max_size=6),
                                    st.one_of(st.integers(-10**6, 10**6), st.text(max_size=8)),
                                    max_size=3), min_size=0, max_size=6)
SPECIAL_SEQ = ["Infinity", "-Infinity", "NaN", "1e999", "null", "[]", "{}", '"x"', "true", "1.5"]


@st.composite
def journals(draw):
    kind = draw(st.sampled_from(["raw", "valid", "mutated"]))
    if kind == "raw":
        return draw(st.binary(max_size=1500))
    data = bytearray(_bytes(_rows(draw(payloads))))
    if kind == "valid":
        return bytes(data)
    for _ in range(draw(st.integers(1, 3))):
        op = draw(st.sampled_from(["flip", "truncate", "insert", "dupline", "delline", "seq", "crlf"]))
        if not data:
            break
        if op == "flip":
            i = draw(st.integers(0, len(data) - 1))
            data[i] = draw(st.integers(0, 255))
        elif op == "truncate":
            del data[draw(st.integers(0, len(data) - 1)):]
        elif op == "insert":
            i = draw(st.integers(0, len(data)))
            data[i:i] = draw(st.binary(min_size=1, max_size=20))
        else:
            lines = bytes(data).split(b"\n")
            i = draw(st.integers(0, len(lines) - 1))
            if op == "dupline":
                lines.insert(i, lines[i])
            elif op == "delline":
                del lines[i]
            elif op == "crlf":
                lines = [ln + b"\r" for ln in lines]
            else:
                tok = draw(st.sampled_from(SPECIAL_SEQ)).encode()
                lines[i] = lines[i].replace(b'"seq":', b'"seq":' + tok + b',"_old":', 1)
            data = bytearray(b"\n".join(lines))
    return bytes(data)


def _tmpdir():
    return tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or None)


@settings(max_examples=400, **PROP)
@given(data=journals())
def test_p1_reader_never_raises_and_agrees_with_reference(data):
    with _tmpdir() as td:
        j = Path(td) / "money_journal_chain.jsonl"
        j.write_bytes(data)
        want = reference_ok(data)
        for fn in (mhc.verify_chain, mhc.verify_settled):
            v = fn(path=j)
            assert isinstance(v, dict) and v["ok"] is want, (fn.__name__, v, data[:200])
        st_ = mhc.chain_status(path=j)
        assert (st_["integrity"] == "OK") is want
        if not want:
            assert st_["errors"], st_


@st.composite
def argvs(draw, journal: str):
    base = draw(st.sampled_from([["--verify-only"], ["verify"], ["verify", "--verify-only"]]))
    path = draw(st.sampled_from(["none", "sep", "eq", "empty", "blank", "bogus"]))
    extra = {"none": [], "sep": ["--path", journal], "eq": [f"--path={journal}"],
             "empty": ["--path", ""], "blank": ["--path", "  "], "bogus": ["--bogus"]}[path]
    argv = base + extra if draw(st.booleans()) else extra + base
    return argv, path in ("empty", "blank", "bogus")


@settings(max_examples=40, **PROP)
@given(data=journals(), pick=st.data())
def test_p2_cli_never_tracebacks_and_exit_codes_are_honest(data, pick):
    with _tmpdir() as td:
        root = Path(td)
        j = root / "money_journal_chain.jsonl"
        j.write_bytes(data)
        argv, usage_error = pick.draw(argvs(str(j)))
        proc = _cli(argv, j, root)
        _no_traceback(proc)
        assert proc.returncode in (0, 1, 2, 3), proc.returncode
        assert j.read_bytes() == data, "the CLI wrote to the journal"
        if usage_error:
            assert proc.returncode == 2 and proc.stdout.strip() == ""
            return
        out = _one_json(proc.stdout)
        want = reference_ok(data)
        assert (proc.returncode == 0) is want, (proc.returncode, out.get("errors"), data[:200])
        assert out["ok"] is want and out["exit_code"] == proc.returncode
