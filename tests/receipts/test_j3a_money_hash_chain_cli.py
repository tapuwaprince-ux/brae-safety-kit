"""shared (read-only CLI): `tools/money_hash_chain.py` CLI is read-only.

Defect on main 128deb81: the script had no argument parsing, so every
invocation (bare, ``--verify-only``, ``--help``, ``verify``, any typo) appended
a $0.01 ``SELF_CHECK`` record to the money journal and then verified. Five
living docs tell operators to run ``--verify-only`` before and after ceremony
steps, so the documented read-only integrity check wrote a money record.

Contract proved here:
  * no invocation writes: bare, ``-h``/``--help``, ``--verify-only``,
    ``verify``, unknown flags, stray positionals. Journal bytes, mtime and the
    directory listing are unchanged; an absent journal (and its directory) is
    never created.
  * exit codes: 0 chain OK; 1 chain FAIL (hash / prev pointer); 2 usage error;
    3 journal missing, unreadable, empty or holding a malformed line.
  * verify-only prints one JSON object and gives the same verdict as the
    operator surface ``chain_status()`` (the bridge ``/api/health.hash_chain``).
  * an existing chain holding old ``SELF_CHECK`` rows verifies unchanged.
  * a concurrent appender is neither blocked nor corrupted by verify-only.

Every chain below is built by the test's own few lines from the hash spec
(``sha256(prev|seq|ts|canonical(payload))``), not by the module's writer. All
journals live under ``tmp_path``; each test asserts that before running the CLI.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

TOOLS = Path(__file__).resolve().parents[2] / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import money_hash_chain as mhc  # noqa: E402

SCRIPT = TOOLS / "money_hash_chain.py"
ZERO = "0" * 64
EXIT_OK, EXIT_FAIL, EXIT_USAGE, EXIT_UNREADABLE = 0, 1, 2, 3
CLI_TIMEOUT_S = 60


# ---------------------------------------------------------------- builders
def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), default=str)


def _h(prev: str, seq: int, ts: str, payload: dict) -> str:
    return hashlib.sha256(f"{prev}|{seq}|{ts}|{_canon(payload)}".encode()).hexdigest()


def _rows(n_moves: int = 3, *, self_checks: int = 2) -> list[dict]:
    """GENESIS, then n_moves money rows interleaved with old CLI SELF_CHECK rows."""
    rows: list[dict] = []
    prev = ZERO
    specs: list[tuple[str, dict, str]] = [
        ("GENESIS", {"marker": "GENESIS", "wave": "WAVE_3_MONEY_RECORD_TRUST"}, "money_hash_chain")
    ]
    for i in range(max(n_moves, self_checks)):
        if i < n_moves:
            specs.append(("TEST_MOVE", {"amount_usd": 1.5 + i, "token": "USDC", "record_type": "TEST_MOVE"},
                          "write_action_ceremony"))
        if i < self_checks:
            # exact shape the old __main__ block appended on every CLI run
            specs.append(("SELF_CHECK", {"amount_usd": 0.01, "note": "cli_self_check", "record_type": "SELF_CHECK"},
                          "money_hash_chain_cli"))
    for seq, (rtype, payload, source) in enumerate(specs):
        ts = f"2026-08-01T00:00:{seq:02d}Z"
        entry = _h(prev, seq, ts, payload)
        rows.append({
            "seq": seq, "ts": ts, "record_type": rtype, "prev_hash": prev, "entry_hash": entry,
            "source": source, "payload": payload,
            "handling_state": "n/a_synchronous_only" if seq == 0 else "unhandled_fault",
        })
        prev = entry
    return rows


def _lines(rows: list[dict]) -> list[str]:
    return [json.dumps(r, separators=(",", ":")) for r in rows]


def _write(path: Path, lines: list[str], *, trailing_newline: bool = True) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = "\n".join(lines) + ("\n" if trailing_newline and lines else "")
    path.write_bytes(text.encode("utf-8"))


def _journal(tmp_path: Path, name: str = "money_journal_chain.jsonl") -> Path:
    return tmp_path / "jdir" / name


def _inside(tmp_path: Path, p: Path) -> None:
    """Guard: the CLI may only ever be pointed at a path inside this test's tmp dir."""
    rp = Path(os.path.realpath(p))
    rt = Path(os.path.realpath(tmp_path))
    assert rp == rt or rt in rp.parents, f"journal path {rp} escapes test tmp dir {rt}"


def _snap(d: Path) -> dict:
    if not d.exists():
        return {"__absent__": True}
    out = {}
    for child in sorted(d.iterdir()):
        st = child.stat()
        out[child.name] = (child.read_bytes() if child.is_file() else None, st.st_mtime_ns, st.st_size)
    return out


def _run(args: list[str], journal: Path, tmp_path: Path, *, env_extra: dict | None = None):
    _inside(tmp_path, journal)
    env = dict(os.environ)
    env["BRAE_SAFETY_JOURNAL_PATH"] = str(journal)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sys.executable, "-B", str(SCRIPT), *args],
        env=env, capture_output=True, text=True, timeout=CLI_TIMEOUT_S, cwd=str(tmp_path),
    )


def _json_out(proc) -> dict:
    return json.loads(proc.stdout)


# Every way an operator has typed (or might mistype) the command.
ALL_INVOCATIONS = [
    pytest.param([], id="bare"),
    pytest.param(["--help"], id="help"),
    pytest.param(["-h"], id="h"),
    pytest.param(["--verify-only"], id="verify-only"),
    pytest.param(["verify"], id="verify-positional"),
    pytest.param(["--verify-onyl"], id="typo-flag"),
    pytest.param(["--bogus"], id="unknown-flag"),
    pytest.param(["verify", "--extra"], id="verify-plus-unknown"),
    pytest.param(["selfcheck"], id="unknown-positional"),
    pytest.param(["--self-check"], id="old-self-check-name"),
]


# ------------------------------------------------------------ never writes
@pytest.mark.parametrize("args", ALL_INVOCATIONS)
def test_a1_no_invocation_writes_existing_journal(tmp_path, args):
    j = _journal(tmp_path)
    _write(j, _lines(_rows()))
    before = _snap(j.parent)
    time.sleep(0.02)  # make an mtime change observable on coarse clocks
    proc = _run(args, j, tmp_path)
    assert _snap(j.parent) == before, f"{args!r} changed the journal dir: rc={proc.returncode} out={proc.stdout[:400]}"
    assert '"appended"' not in proc.stdout, f"{args!r} reported an appended record"


@pytest.mark.parametrize("args", ALL_INVOCATIONS)
def test_a2_no_invocation_creates_absent_journal_or_dir(tmp_path, args):
    j = tmp_path / "never_made" / "money_journal_chain.jsonl"
    top_before = sorted(p.name for p in tmp_path.iterdir())
    proc = _run(args, j, tmp_path)
    assert not j.parent.exists(), f"{args!r} created {j.parent} (rc={proc.returncode})"
    assert not j.exists()
    assert sorted(p.name for p in tmp_path.iterdir()) == top_before


# ---------------------------------------------------------------- exit codes
@pytest.mark.parametrize("args", [["--verify-only"], ["verify"]])
def test_a3_verify_ok_exit0_machine_readable(tmp_path, args):
    rows = _rows(n_moves=4, self_checks=3)
    j = _journal(tmp_path)
    _write(j, _lines(rows))
    proc = _run(args, j, tmp_path)
    assert proc.returncode == EXIT_OK, proc.stdout + proc.stderr
    out = _json_out(proc)
    assert out["ok"] is True
    assert out["integrity"] == "OK"
    assert out["verdict"] == "OK"
    assert out["exit_code"] == EXIT_OK
    assert out["entries"] == len(rows)
    assert out["head_hash"] == rows[-1]["entry_hash"]
    assert out["errors"] == []
    assert out["writes"] == 0
    assert Path(out["path"]) == j


@pytest.mark.parametrize("args", [[], ["--bogus"], ["--verify-onyl"], ["selfcheck"], ["verify", "--extra"],
                                  ["--self-check"]])
def test_a4_usage_errors_exit2(tmp_path, args):
    j = _journal(tmp_path)
    _write(j, _lines(_rows()))
    proc = _run(args, j, tmp_path)
    assert proc.returncode == EXIT_USAGE, f"{args!r} rc={proc.returncode} out={proc.stdout[:300]}"
    assert proc.stdout.strip() == "", "usage errors print nothing on stdout (no verdict, no record)"


@pytest.mark.parametrize("args", [["--help"], ["-h"]])
def test_a5_help_exit0_names_read_only_contract(tmp_path, args):
    j = _journal(tmp_path)
    _write(j, _lines(_rows()))
    proc = _run(args, j, tmp_path)
    assert proc.returncode == EXIT_OK
    text = proc.stdout
    assert "--verify-only" in text and "never writes" in text.lower()
    for code in ("0", "1", "2", "3"):
        assert code in text


# ------------------------------------------------------- corrupt journals
def _tamper_hash(rows):
    rows[2]["payload"]["amount_usd"] = 999.0  # entry_hash no longer matches
    return _lines(rows), {}


def _tamper_prev(rows):
    rows[3]["prev_hash"] = "ab" * 32
    return _lines(rows), {}


def _truncate_last(rows):
    ls = _lines(rows)
    ls[-1] = ls[-1][: len(ls[-1]) // 2]
    return ls, {"trailing_newline": False}


def _non_json_middle(rows):
    ls = _lines(rows)
    ls.insert(2, "this is not json")
    return ls, {}


def _non_object_line(rows):
    ls = _lines(rows)
    ls.insert(2, "[1, 2, 3]")
    return ls, {}


def _bad_seq_type(rows):
    rows[2]["seq"] = "two"
    return _lines(rows), {}


@pytest.mark.parametrize(
    "mutate,expected",
    [
        pytest.param(_tamper_hash, EXIT_FAIL, id="bad-entry-hash"),
        pytest.param(_tamper_prev, EXIT_FAIL, id="bad-prev-pointer"),
        pytest.param(_truncate_last, EXIT_UNREADABLE, id="truncated-last-line"),
        pytest.param(_non_json_middle, EXIT_UNREADABLE, id="non-json-line"),
        pytest.param(_non_object_line, EXIT_UNREADABLE, id="json-non-object-line"),
        pytest.param(_bad_seq_type, EXIT_UNREADABLE, id="non-integer-seq"),
    ],
)
@pytest.mark.parametrize("args", [["--verify-only"], ["verify"]])
def test_a6_corrupt_chain_nonzero_and_untouched(tmp_path, mutate, expected, args):
    lines, kw = mutate(_rows())
    j = _journal(tmp_path)
    _write(j, lines, **kw)
    before = _snap(j.parent)
    proc = _run(args, j, tmp_path)
    assert proc.returncode == expected, proc.stdout + proc.stderr
    out = _json_out(proc)
    assert out["ok"] is False and out["integrity"] == "FAIL" and out["exit_code"] == expected
    assert out["errors"], "a failed verdict names its error"
    assert _snap(j.parent) == before


def test_a7_empty_file_exit3(tmp_path):
    j = _journal(tmp_path)
    j.parent.mkdir(parents=True)
    j.write_bytes(b"")
    proc = _run(["--verify-only"], j, tmp_path)
    assert proc.returncode == EXIT_UNREADABLE
    out = _json_out(proc)
    assert out["ok"] is False and out["fault"] == "journal_empty"
    assert j.read_bytes() == b""


def test_a8_missing_journal_exit3_fail_closed(tmp_path):
    j = tmp_path / "absent" / "money_journal_chain.jsonl"
    proc = _run(["--verify-only"], j, tmp_path)
    assert proc.returncode == EXIT_UNREADABLE
    out = _json_out(proc)
    assert out["ok"] is False and out["fault"] == "journal_missing"
    assert not j.parent.exists()


def test_a9_invalid_utf8_exit3(tmp_path):
    j = _journal(tmp_path)
    _write(j, _lines(_rows()))
    with open(j, "ab") as fh:
        fh.write(b"\xff\xfe\xfd not utf8\n")
    proc = _run(["--verify-only"], j, tmp_path)
    assert proc.returncode == EXIT_UNREADABLE, proc.stdout + proc.stderr
    assert _json_out(proc)["ok"] is False


def test_a10_directory_as_journal_exit3(tmp_path):
    j = _journal(tmp_path)
    j.mkdir(parents=True)
    proc = _run(["--verify-only"], j, tmp_path)
    assert proc.returncode == EXIT_UNREADABLE
    assert _json_out(proc)["ok"] is False


# ------------------------------------------------ old SELF_CHECK rows / parity
def test_b1_chain_with_old_self_check_rows_verifies_unchanged(tmp_path):
    rows = _rows(n_moves=2, self_checks=5)
    assert sum(1 for r in rows if r["record_type"] == "SELF_CHECK") == 5
    j = _journal(tmp_path)
    _write(j, _lines(rows))
    v = mhc.verify_chain(path=j)
    assert v["ok"] is True
    assert v["entries"] == len(rows)
    assert v["head_hash"] == v["tail_hash"] == rows[-1]["entry_hash"]
    assert v["errors"] == []
    proc = _run(["--verify-only"], j, tmp_path)
    assert proc.returncode == EXIT_OK and _json_out(proc)["entries"] == len(rows)


def test_b2_module_hash_matches_spec_and_writer_unchanged(tmp_path):
    """Record format, hashing and append semantics are untouched by the CLI change."""
    j = _journal(tmp_path, "writer.jsonl")
    e = mhc.append_money_record("TEST_MOVE", {"amount_usd": 2.0}, path=j, source="t")
    rows = [json.loads(ln) for ln in j.read_text().splitlines()]
    assert [r["record_type"] for r in rows] == ["GENESIS", "TEST_MOVE"]
    assert rows[1] == e
    assert e["entry_hash"] == _h(e["prev_hash"], e["seq"], e["ts"], e["payload"])
    assert e["prev_hash"] == rows[0]["entry_hash"]
    assert set(e) == {"seq", "ts", "record_type", "prev_hash", "entry_hash", "source", "payload", "handling_state"}
    assert mhc.verify_chain(path=j)["ok"] is True


@pytest.mark.parametrize("mutate", [None, _tamper_hash, _tamper_prev, _non_json_middle])
def test_b3_verify_only_matches_chain_status_surface(tmp_path, mutate):
    rows = _rows()
    lines, kw = (mutate(rows) if mutate else (_lines(rows), {}))
    j = _journal(tmp_path)
    _write(j, lines, **kw)
    surface = mhc.chain_status(path=j)
    out = _json_out(_run(["--verify-only"], j, tmp_path))
    for key in ("integrity", "entries", "head_hash", "tail_hash", "errors", "path"):
        assert out[key] == surface[key], key


def test_b4_path_flag_reads_given_file_and_ignores_env(tmp_path):
    j = _journal(tmp_path, "explicit.jsonl")
    _write(j, _lines(_rows()))
    env_target = tmp_path / "env_never_made" / "j.jsonl"
    proc = _run(["--verify-only", "--path", str(j)], env_target, tmp_path)
    assert proc.returncode == EXIT_OK, proc.stdout + proc.stderr
    assert Path(_json_out(proc)["path"]) == j
    assert not env_target.parent.exists()


# --------------------------------------------------- verify_chain robustness
@pytest.mark.parametrize("mutate", [_non_object_line, _bad_seq_type])
def test_c1_verify_chain_never_raises_on_malformed_rows(tmp_path, mutate):
    lines, kw = mutate(_rows())
    j = _journal(tmp_path)
    _write(j, lines, **kw)
    v = mhc.verify_chain(path=j)  # main raised AttributeError / ValueError here
    assert v["ok"] is False and v["errors"]
    assert mhc.chain_status(path=j)["integrity"] == "FAIL"
    assert mhc.hash_chain_integrity_attestation(path=j)["status"] == "FAIL"


@pytest.mark.skipif(hasattr(os, "geteuid") and os.geteuid() == 0, reason="root ignores file modes")
def test_c2_verify_chain_unreadable_file_fails_closed(tmp_path):
    j = _journal(tmp_path)
    _write(j, _lines(_rows()))
    j.chmod(0)
    try:
        v = mhc.verify_chain(path=j)  # main raised PermissionError here
        assert v["ok"] is False
        proc = _run(["--verify-only"], j, tmp_path)
        assert proc.returncode == EXIT_UNREADABLE
    finally:
        j.chmod(0o600)


# ------------------------------------------------------------- concurrency
_APPENDER = r"""
import sys
sys.path.insert(0, sys.argv[1])
from pathlib import Path
import money_hash_chain as m
p = Path(sys.argv[2])
for i in range(int(sys.argv[3])):
    m.append_money_record("TEST_MOVE", {"amount_usd": 0.5, "i": i, "pad": "x" * 200}, path=p, source="t")
print("APPENDER_DONE")
"""


def test_d1_concurrent_appender_not_blocked_or_corrupted(tmp_path):
    j = _journal(tmp_path)
    _inside(tmp_path, j)
    n = 150
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", BRAE_SAFETY_JOURNAL_PATH=str(j))
    # seed so verify always has a genesis to read
    mhc.append_money_record("TEST_MOVE", {"amount_usd": 0.5, "seed": True}, path=j, source="t")
    appender = subprocess.Popen(
        [sys.executable, "-B", "-c", _APPENDER, str(TOOLS), str(j), str(n)],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    codes = []
    deadline = time.monotonic() + 120
    try:
        while appender.poll() is None and time.monotonic() < deadline:
            proc = _run(["--verify-only"], j, tmp_path)
            codes.append(proc.returncode)
            assert proc.returncode == EXIT_OK, f"verify during append: {proc.stdout[:400]}"
        out, err = appender.communicate(timeout=120)
    finally:
        if appender.poll() is None:
            appender.kill()
    assert appender.returncode == 0 and "APPENDER_DONE" in out, err
    assert codes, "verify never ran while the appender was live"
    final = _run(["--verify-only"], j, tmp_path)
    assert final.returncode == EXIT_OK
    # GENESIS + seed + n appends; verify-only added nothing
    assert _json_out(final)["entries"] == 2 + n
    assert "SELF_CHECK" not in j.read_text()
