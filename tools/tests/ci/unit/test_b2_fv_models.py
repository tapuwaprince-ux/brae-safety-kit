"""WriteGate and Deploy proof tables, asserted equal to their PROOFS.tsv rows.

test_fv_registry.py runs every PROOFS.tsv row through tools/tests/ci/unit/_fv.py
(each passing cfg passes, each mutant is rejected by exactly its named invariant,
each witness is reachable). This file keeps the cfg -> invariant tables typed by
hand and asserts they equal the registry rows, so emptying or editing a cell fails
a test instead of quietly retiring a proof.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _fv  # noqa: E402

TOOLS = _fv.TOOLS

# Typed by hand; not read from PROOFS.tsv. Every outcome below was confirmed by a real _fv run (pinned jar).
TABLES = {
    "engine_config_write_gate_fv": {
        "spec": "WriteGate.tla",
        "passing": ("WriteGate.cfg", "Rollback.cfg"),
        "mutants": {
            "WriteGate_mutant_reusable_grant.cfg": "SingleUse",
            # design: P1 re-targeted at the journal; single use from memory only fails across a restart.
            "WriteGate_mutant_journal_skipped.cfg": "SingleUse",
            "Rollback_mutant_gt.cfg": "RefuseAtExpiry",
            # policy-bounds B-6: the bound check must use the new value; a dial grant is exactly the dial path.
            "WriteGate_mutant_bound_uses_old_value.cfg": "WrittenInBounds",
            "WriteGate_mutant_dial_grant_two_paths.cfg": "DialOnePath",
        },
        "witnesses": {},
        "model_based_test": "-",
        "money_path": "config_write",
        "globs": ("WriteGate*.cfg", "Rollback*.cfg"),
    },
    "live_deploy_fv": {
        "spec": "Deploy.tla",
        "passing": ("Deploy.cfg", "Deploy_liveness.cfg"),
        "mutants": {
            "Deploy_mutant_skip_window.cfg": "NoWriteInWindow",
            "Deploy_mutant_no_cas.cfg": "NoSilentLoss",
            "Deploy_mutant_overwrite_unknown.cfg": "NoSilentLoss",
            "Deploy_mutant_no_installed_check.cfg": "NoSilentLoss",
            "Deploy_mutant_config_clobber.cfg": "LiveOwnedKept",
            "Deploy_mutant_skip_recover.cfg": "OneReleaseAtRest",
            "Deploy_mutant_activate_early.cfg": "IdentityTruth",
            "Deploy_mutant_no_pipeline_lock.cfg": "SingleWriter",
            "Deploy_mutant_delete_on_remove.cfg": "NoSilentLoss",
            # M6.1-1/-4: health observed; the rollback H2 must expect the journaled baseline
            "Deploy_mutant_rb_h2_expects_release.cfg": "RollbackNotFalseEmergency",
            "Deploy_mutant_rb_h2_expects_new.cfg": "RollbackNotFalseEmergency",
            "Deploy_mutant_rb_h2_unreachable_exact.cfg": "RollbackNotFalseEmergency",  # #68 r1
        },
        "witnesses": {
            "Deploy_witness_EditInPhase2Survives.cfg": "W_EditInPhase2Survives",
            "Deploy_witness_CrashInPhase2RecoveredOld.cfg": "W_CrashInPhase2RecoveredOld",
            "Deploy_witness_CrashAfterActivationRecoveredNew.cfg": "W_CrashAfterActivationRecoveredNew",
            "Deploy_witness_ImportThenDeploy.cfg": "W_ImportThenDeploy",
            "Deploy_witness_ConfigDriftKept.cfg": "W_ConfigDriftKept",
            "Deploy_witness_HeldSurvivesDeploy.cfg": "W_HeldSurvivesDeploy",
        },
        "model_based_test": "-",
        "money_path": "deploy",
        "globs": ("Deploy*.cfg",),
    },
}


def _row(fv: str) -> _fv.ProofRow:
    rows = [r for r in _fv.load_proofs() if r.dir == fv]
    if not rows:
        pytest.fail(f"{fv} PROOFS row absent: awaiting the B-s5 registry commit "
                    f"(tools/tests/ci/fv/PROOFS.tsv has no {fv} line; this test fails until it does)")
    assert len(rows) == 1, f"{fv}: {len(rows)} PROOFS.tsv rows (want 1)"
    return rows[0]


@pytest.mark.parametrize("fv", sorted(TABLES))
def test_table_equals_the_proofs_row(fv: str) -> None:
    t, row = TABLES[fv], _row(fv)
    assert row.spec == t["spec"]
    assert sorted(row.passing) == sorted(t["passing"]) and len(row.passing) == len(t["passing"])
    assert sorted(row.mutants) == sorted(t["mutants"].items()), f"{fv}: PROOFS mutants cell differs from the table"
    assert sorted(row.witnesses) == sorted(t["witnesses"].items())
    assert row.model_based_test == t["model_based_test"]
    assert row.money_path == t["money_path"]


def test_counts() -> None:
    d = TABLES["live_deploy_fv"]
    assert (len(d["passing"]), len(d["mutants"]), len(d["witnesses"])) == (2, 12, 6)
    w = TABLES["engine_config_write_gate_fv"]
    assert (len(w["passing"]), len(w["mutants"])) == (2, 5)


@pytest.mark.parametrize("fv", sorted(TABLES))
def test_every_named_file_exists_and_each_mutant_checks_its_invariant(fv: str) -> None:
    t, base = TABLES[fv], TOOLS / fv
    assert (base / t["spec"]).is_file()
    if t["model_based_test"] not in ("", "-"):
        assert (TOOLS.parent / t["model_based_test"]).is_file()
    for cfg in t["passing"]:
        assert (base / cfg).is_file(), cfg
    for cfg, inv in {**t["mutants"], **t["witnesses"]}.items():
        assert inv in _fv.cfg_invariants(base, cfg), f"{cfg} does not check {inv}"


@pytest.mark.parametrize("fv", sorted(TABLES))
def test_every_cfg_is_listed(fv: str) -> None:
    t, base = TABLES[fv], TOOLS / fv
    on_disk = {p.name for g in t["globs"] for p in base.glob(g)}
    assert on_disk == set(t["passing"]) | set(t["mutants"]) | set(t["witnesses"]), on_disk
