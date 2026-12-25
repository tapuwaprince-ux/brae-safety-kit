#!/usr/bin/env python3
"""Generates RailSettlement_*.cfg. Usage: python3 gen_cfgs.py [out_dir]

One passing cfg per rate profile (every invariant), one cfg per (mutant, named invariant) pair,
one cfg per witness. test_b19_tla.py checks the tracked cfgs equal render().
"""
from __future__ import annotations

import sys
from pathlib import Path

ALL = ["TypeOK", "UnitPriceOne", "NoDilution", "PendingNotBook", "ConservedNet", "FreshOnly",
       "RedeemWithinCash", "FeeFromAccrual", "SettleOnce", "ZeroRateZeroFee"]
PROFILES = {
    "zero": dict(CeilM=0, CeilY=0),
    "rates": dict(CeilM=1, CeilY=1, MaxEpoch=1, MaxReqs=1),
}
# Abstract model sizes (atoms, units, steps): proof parameters, not production balances. Chosen so each
# mutant is reachable (a price swing large enough for a whole-atom dilution, free cash short
# enough for a partial redemption) while every passing run stays well under a minute.
COMMON = dict(CashB=8, CashS=2, QtyB=1, QtyS=0, MarkPx="{1, 9}", UnitsB=2, UnitsS=1, RedAmts="{2}",
              MaxMoves=1, MaxReqs=2, MaxYields=1, MaxRateChanges=1,
              SubAmts="{9}", YieldAmts="{4}", MaxT=2, MaxEpoch=2, RateDen=4)
MUTANTS = {
    "settle_at_stale_book": (["FreshOnly", "NoDilution"], "zero", "Cut takes a non-FRESH attestation (or one not later than the requests it settles)."),
    "pending_counted_in_book": (["PendingNotBook", "NoDilution"], "zero", "The attestation counts the rail's pending subscription cash in the book's gross."),
    "price_per_rail": (["UnitPriceOne"], "zero", "Each rail is told its own chain's price instead of the one unit price."),
    "round_up_units": (["NoDilution", "ConservedNet"], "zero", "A subscription mints ceil(cash / price) units and keeps all the cash."),
    "fee_on_book_mark": (["FeeFromAccrual"], "rates", "A yield share accrues on an unrealized mark gain (an unrealised gain)."),
    "redeem_forces_sale": (["RedeemWithinCash"], "zero", "A redemption beyond free cash sells the chain's position to pay in full."),
    "double_settle": (["SettleOnce"], "zero", "After a crash with a settle in flight, the engine forgets it and sends again."),
    "accrue_on_unknown": (["FreshOnly"], "zero", "Management accrues on a non-FRESH attestation sample."),
}
WITNESSES = {
    "cross": ("W_cross", "zero", "A subscription on one rail and a redemption on the other in one epoch."),
    "partial": ("W_partial", "zero", "A redemption left partly pending (free cash short)."),
    "yield": ("W_yield", "rates", "A yield payment that accrues a share."),
    "unknown_booked": ("W_unknown_booked", "zero", "An unknown settle outcome later confirmed and booked once."),
}


def body(profile: str, mutant: str, invariants: list) -> str:
    consts = {**COMMON, **PROFILES[profile], "MUTANT": f'"{mutant}"'}
    lines = ["SPECIFICATION Spec", "CONSTANTS"]
    lines += [f"  {k} = {v}" for k, v in consts.items()]
    lines += [f"INVARIANT {inv}" for inv in invariants]
    lines.append("CHECK_DEADLOCK FALSE")
    return "\n".join(lines) + "\n"


def render() -> dict:
    out = {}
    for profile in PROFILES:
        head = f"\\* Passing model ({profile} rates profile): every invariant holds. TLC must report: No error has been found.\n"
        out[f"RailSettlement_{profile}.cfg"] = head + body(profile, "none", ALL)
    for m, (invs, profile, why) in MUTANTS.items():
        for inv in invs:
            head = f"\\* Mutant {m}: {why} TLC must report: Invariant {inv} is violated.\n"
            out[f"RailSettlement_mutant_{m}__{inv}.cfg"] = head + body(profile, m, [inv])
    for w, (inv, profile, why) in WITNESSES.items():
        head = f"\\* Witness {w}: {why} Must be reachable. TLC must report: Invariant {inv} is violated.\n"
        out[f"RailSettlement_witness_{w}.cfg"] = head + body(profile, "none", [inv])
    return out


def main(argv: list) -> int:
    fv = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent
    for old in fv.glob("RailSettlement_*.cfg"):
        old.unlink()
    for name, text in render().items():
        (fv / name).write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
