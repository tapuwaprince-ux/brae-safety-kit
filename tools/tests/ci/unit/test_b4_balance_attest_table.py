"""BalanceAttest proof table, asserted equal to its PROOFS.tsv row.

test_fv_registry.py runs every PROOFS.tsv row through TLC. This file keeps the
cfg -> invariant table typed by hand and asserts that:
  (a) every BalanceAttest_mutant_*.cfg / BalanceAttest_witness_*.cfg on disk is in the table;
  (b) each cfg's INVARIANT lines include the invariant the table names for it;
  (c) the table equals the balance_attest_fv row of tools/tests/ci/fv/PROOFS.tsv.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _fv  # noqa: E402

FV_DIR = "balance_attest_fv"
MODEL = _fv.TOOLS / FV_DIR

# Typed from addendum A5 and this lane's model design; not read from PROOFS.tsv.
SPEC = "BalanceAttest.tla"
PASSING = ("BalanceAttest.cfg",)
INVARIANTS = (
    "FreshImpliesInputsFresh",
    "FreshImpliesQuorum",
    "FreshImpliesSourcesAgree",
    "YoungNeverUnknown",
    "CreditNeverAboveObserved",
    "YoungUpMoveCreditsZero",
)
MUTANTS = {
    "BalanceAttest_mutant_quorum_of_one.cfg": "FreshImpliesQuorum",
    "BalanceAttest_mutant_stale_balance_fresh.cfg": "FreshImpliesInputsFresh",
    "BalanceAttest_mutant_divergence_skipped.cfg": "FreshImpliesSourcesAgree",
    "BalanceAttest_mutant_young_forces_unknown.cfg": "YoungNeverUnknown",
    "BalanceAttest_mutant_young_credits_up.cfg": "YoungUpMoveCreditsZero",
}
WITNESSES = {
    "BalanceAttest_witness_fresh_with_young.cfg": "W_fresh_with_young",
    "BalanceAttest_witness_unknown_on_missing_price.cfg": "W_unknown_on_missing_price",
}
MODEL_BASED_TEST = "-"
MONEY_PATH = "balance.attest"
ROW_ABSENT = "balance_attest_fv PROOFS row absent"

_MUTANT_CONST = re.compile(r'\bMutant\s*=\s*"([a-z_]+)"')


def _on_disk(pattern: str) -> set[str]:
    return {p.name for p in MODEL.glob(pattern)}


def _cfg_text(cfg: str) -> str:
    text = (MODEL / cfg).read_text(encoding="utf-8")
    return "\n".join(line.split("\\*", 1)[0] for line in text.splitlines())


# --------------------------------------------------------------------------- the table itself

def test_table_is_well_typed() -> None:
    assert len(set(INVARIANTS)) == 6
    assert set(MUTANTS.values()) <= set(INVARIANTS)
    assert len(set(MUTANTS.values())) == len(MUTANTS), "each mutant has its own invariant"
    assert all(inv.startswith("W_") for inv in WITNESSES.values())
    assert not (set(PASSING) & set(MUTANTS)) and not (set(PASSING) & set(WITNESSES))
    assert not (set(MUTANTS) & set(WITNESSES))


def test_model_dir_is_discovered() -> None:
    assert FV_DIR in _fv.discover_fv_dirs()
    assert (MODEL / SPEC).is_file()


# --------------------------------------------------------------------------- (a) disk == table

def test_mutant_cfgs_on_disk_equal_table() -> None:
    assert _on_disk("BalanceAttest_mutant_*.cfg") == set(MUTANTS)


def test_witness_cfgs_on_disk_equal_table() -> None:
    assert _on_disk("BalanceAttest_witness_*.cfg") == set(WITNESSES)


def test_every_cfg_on_disk_is_typed() -> None:
    assert _on_disk("*.cfg") == set(PASSING) | set(MUTANTS) | set(WITNESSES)


def test_every_cfg_maps_to_the_spec() -> None:
    for cfg in (*PASSING, *MUTANTS, *WITNESSES):
        assert _fv.spec_for(MODEL, cfg) == SPEC, cfg


# --------------------------------------------------------------------------- (b) cfg checks its invariant

def test_passing_cfgs_check_every_invariant_unmutated() -> None:
    for cfg in PASSING:
        listed = _fv.cfg_invariants(MODEL, cfg)
        assert set(INVARIANTS) <= set(listed), (cfg, listed)
        assert _MUTANT_CONST.findall(_cfg_text(cfg)) == ["none"], cfg


@pytest.mark.parametrize("cfg", sorted(MUTANTS))
def test_mutant_cfg_checks_its_invariant(cfg: str) -> None:
    listed = _fv.cfg_invariants(MODEL, cfg)
    assert MUTANTS[cfg] in listed, (cfg, listed)
    # All six are checked, so "rejected by exactly one named invariant" is what TLC is asked to show.
    assert set(INVARIANTS) <= set(listed), (cfg, listed)
    name = cfg[len("BalanceAttest_mutant_"):-len(".cfg")]
    assert _MUTANT_CONST.findall(_cfg_text(cfg)) == [name], cfg


@pytest.mark.parametrize("cfg", sorted(WITNESSES))
def test_witness_cfg_checks_its_invariant(cfg: str) -> None:
    assert _fv.cfg_invariants(MODEL, cfg) == [WITNESSES[cfg]], cfg
    assert _MUTANT_CONST.findall(_cfg_text(cfg)) == ["none"], cfg


def test_spec_defines_every_named_predicate_and_mutant() -> None:
    text = (MODEL / SPEC).read_text(encoding="utf-8")
    for name in (*INVARIANTS, *WITNESSES.values()):
        assert re.search(rf"^{name} ==", text, re.M), name
    for cfg in MUTANTS:
        name = cfg[len("BalanceAttest_mutant_"):-len(".cfg")]
        assert f'"{name}"' in text, name


# --------------------------------------------------------------------------- (c) table == PROOFS row

def test_table_equals_proofs_row() -> None:
    rows = [row for row in _fv.load_proofs() if row.dir == FV_DIR]
    if not rows:
        pytest.fail(ROW_ABSENT)
    assert len(rows) == 1, f"{len(rows)} {FV_DIR} rows in PROOFS.tsv"
    row = rows[0]
    assert row.spec == SPEC
    assert sorted(row.passing) == sorted(PASSING)
    assert len(row.mutants) == len(dict(row.mutants)) and dict(row.mutants) == MUTANTS
    assert len(row.witnesses) == len(dict(row.witnesses)) and dict(row.witnesses) == WITNESSES
    assert row.model_based_test == MODEL_BASED_TEST
    assert row.money_path == MONEY_PATH
