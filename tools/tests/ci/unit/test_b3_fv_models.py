"""SellGate proof table (tools/sell_gate_fv/), asserted equal to its PROOFS.tsv row.

test_fv_registry.py runs every PROOFS.tsv row through tools/tests/ci/unit/_fv.py.
This file keeps the cfg -> invariant table typed by hand and asserts it equals the
sell_gate_fv row, so emptying or editing a cell fails a test instead of quietly
retiring a proof.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _fv  # noqa: E402

TOOLS = _fv.TOOLS
FV = "sell_gate_fv"
SPEC = "SellGate.tla"
MODEL_BASED_TEST = "-"
MONEY_PATH = "sell"

# Typed by hand; not read from PROOFS.tsv. Every outcome below was confirmed by a real _fv run.
PASSING = ("SellGate.cfg",                 # no cap limit configured, buys refuse
           "SellGate_limit_landed.cfg")    # cap limit present
MUTANTS = {
    "SellGate_mutant_sell_consults_cap.cfg": "SellRefusedOnlyBySafety",
    "SellGate_mutant_sell_cap_shrinks.cfg": "SellNeverShrunk",
    "SellGate_mutant_sell_counts_spend.cfg": "SellsAreNotSpend",
    "SellGate_mutant_buy_skips_cap.cfg": "BuyRefusedOverCap",
    "SellGate_mutant_unknown_as_sell.cfg": "BuyRefusedOverCap",
    "SellGate_mutant_buy_ignores_missing_limit.cfg": "BuysRefuseUntilLimits",
    "SellGate_mutant_panic_skips_bound.cfg": "PanicBoundOnEveryPanic",
    "SellGate_mutant_panic_takes_floor.cfg": "PanicNotFloored",
    "SellGate_mutant_fee_params_fallback.cfg": "FeeEstimateNeedsParams",
    "SellGate_mutant_fee_starts_high.cfg": "FeeZeroUntilFailedLand",
    "SellGate_mutant_fee_uncapped.cfg": "FeeNeverAboveRecentMax",
}
WITNESSES: dict[str, str] = {}


def _row() -> _fv.ProofRow:
    rows = [r for r in _fv.load_proofs() if r.dir == FV]
    if not rows:
        pytest.fail(f"{FV} PROOFS row absent: awaiting A-s5 registry commit "
                    f"(tools/tests/ci/fv/PROOFS.tsv has no {FV} line; this test fails until it does)")
    assert len(rows) == 1, f"{FV}: {len(rows)} PROOFS.tsv rows (want 1)"
    return rows[0]


def test_table_equals_the_proofs_row() -> None:
    row = _row()
    assert row.spec == SPEC
    assert sorted(row.passing) == sorted(PASSING) and len(row.passing) == len(PASSING)
    assert sorted(row.mutants) == sorted(MUTANTS.items()), "PROOFS mutants cell differs from the typed table"
    assert sorted(row.witnesses) == sorted(WITNESSES.items())
    assert row.model_based_test == MODEL_BASED_TEST
    assert row.money_path == MONEY_PATH


def test_table_has_two_passing_cfgs_and_eleven_mutants() -> None:
    assert len(PASSING) + len(MUTANTS) == 13


def test_every_named_file_exists_and_each_mutant_checks_its_invariant() -> None:
    base = TOOLS / FV
    assert (base / SPEC).is_file()
    if MODEL_BASED_TEST not in ("", "-"):
        assert (TOOLS.parent / MODEL_BASED_TEST).is_file()
    for cfg in PASSING:
        assert (base / cfg).is_file(), cfg
        assert _fv.spec_for(base, cfg) == SPEC
    for cfg, inv in MUTANTS.items():
        assert inv in _fv.cfg_invariants(base, cfg), f"{cfg} does not check {inv}"
        assert _fv.spec_for(base, cfg) == SPEC


def test_every_mutant_cfg_is_listed() -> None:
    on_disk = {p.name for p in (TOOLS / FV).glob("SellGate*.cfg")}
    assert on_disk == set(PASSING) | set(MUTANTS), on_disk
