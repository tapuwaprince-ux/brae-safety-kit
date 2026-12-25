"""Model parity model, formal specification, checked by TLC.

  * the Base and Solana configurations (two slices each) and the side-by-side one pass every
    safety invariant;
  * the Base liveness configuration passes ``AllowanceClears``;
  * each of the thirteen 4.10 mutants fails with every invariant 4.10 names for it;
  * each 4.10 witness is reachable (its negation is violated).

The mutant table, the witness list and the invariant names are typed here from
4.10 (X-11), not read from the model. A missing Java or jar FAILS (it never
skips). The jar must be the pinned tla2tools.jar v1.7.4 (sha256 below). Jar
lookup: TLA_TOOLS_JAR, TLA2TOOLS_JAR, <fv dir>/tla2tools.jar, $HOME/tla2tools.jar,
then the toolchain cache <dir of PATH java>/../tla2tools.jar.
Workers (shared, _fv.tlc_workers): passing cfgs use TLC_WORKERS or the available CPUs; mutants and witnesses use one.
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _fv  # noqa: E402  the one TLC launcher: identical runs reused, pass-mode workers (shared)

TOOLS = Path(__file__).resolve().parents[3]
FV = TOOLS / "chain_parity_fv"
MODULE = "ChainGates"
JAR_SHA = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

# 4.10 invariant table (the safety rows) and the one liveness row.
SAFETY = (
    "SameOrder", "NoArmBeforeGates", "UnreadRefuses", "SellNeverWidens", "WithinBalance",
    "FeeWithinCeiling", "BoundInBytes", "NoPublicOnSignPath", "RefusalLeavesNothing",
    "SellNeedsNoBuyInput", "ExitNotBlockedByView",
)
LIVENESS = ("AllowanceClears",)

# 4.10 mutant table: mutant -> every invariant it must violate.
MUTANTS = {
    "solana_skips_balance": ("SameOrder", "WithinBalance"),
    "base_skips_impact": ("SameOrder",),
    "unparsable_impact_passes": ("UnreadRefuses",),
    "unread_as_zero": ("UnreadRefuses",),
    "approve_before_gates": ("NoArmBeforeGates",),
    "no_revoke_on_refusal": ("RefusalLeavesNothing", "AllowanceClears"),
    "retry_widens_sell": ("SellNeverWidens",),
    "fee_from_quote_dict": ("FeeWithinCeiling",),
    "no_fee_ceiling": ("FeeWithinCeiling",),
    "minout_unbound": ("BoundInBytes",),
    "public_in_sign_role": ("NoPublicOnSignPath",),
    "buy_fact_blocks_sell": ("SellNeedsNoBuyInput",),
    "exit_waits_for_view": ("ExitNotBlockedByView",),
    # Shadow-mode enforcement invariants
    "shadow_refuses": ("ShadowNeverRefuses",),
    "enforce_differs_by_chain": ("SameEnforced",),
}
# the invariants the shipped enforcement shape adds (cfg "shadow").
SHADOW_ENFORCEMENT_INVARIANTS = ("ShadowNeverRefuses", "SameEnforced")
MUTANT_CASES = sorted((m, inv) for m, invs in MUTANTS.items() for inv in invs)

# 4.10 witnesses: "A full buy and a full sell on each chain. A protective sell that completes while
# the view is STALE. A Base sell refused at gate 12 after a confirmed approval that ends ABORTED with
# the allowance at zero. A sell capped to the attested quantity. A failover from one paid endpoint
# to the other. A SELL that passes while the policy surface is invalid."
WITNESSES = {
    "full_buy_base": "W_full_buy",
    "full_buy_solana": "W_full_buy",
    "full_sell_base": "W_full_sell",
    "full_sell_solana": "W_full_sell",
    "exit_while_stale": "W_exit_while_stale",
    "refused_after_approval": "W_refused_after_approval",
    "sell_capped": "W_sell_capped",
    "failover": "W_failover",
    "sell_policy_invalid": "W_sell_policy_invalid",
}
PASSING = ("base", "base_flip", "solana", "solana_flip", "both", "live_base", "shadow")
CHAIN_OF = {"base": '{"base"}', "solana": '{"solana"}', "both": '{"base", "solana"}',
            "base_flip": '{"base"}', "solana_flip": '{"solana"}'}


def _lane_cache() -> Path | None:
    """The toolchain jar cache: the unit step wipes $HOME, so the pinned jar is found beside the
    PATH java ($LANE_ROOT/bin/java -> $LANE_ROOT/tla2tools.jar), without resolving the symlink."""
    java = shutil.which("java")
    return Path(java).parent.parent / "tla2tools.jar" if java else None


def _jar() -> Path:
    candidates = (os.environ.get("TLA_TOOLS_JAR"), os.environ.get("TLA2TOOLS_JAR"), FV / "tla2tools.jar",
                  Path.home() / "tla2tools.jar", _lane_cache())
    for candidate in candidates:
        if candidate and Path(candidate).is_file():
            return Path(candidate)
    pytest.fail("tla2tools.jar not found (TLA_TOOLS_JAR, TLA2TOOLS_JAR, fv dir, $HOME, lane cache beside PATH java):"
                " the 4.10 proof cannot be accepted")


def _java() -> str:
    java = shutil.which("java")
    if java is None:
        pytest.fail("java not found: the 4.10 proof cannot be accepted")
    return java


def tlc(cfg: str, tmp_path: Path, timeout: int = 1800) -> str:
    jar = _jar()
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == JAR_SHA, "tla2tools.jar is not the pinned v1.7.4"
    # One launcher for the suite (_fv.tlc_completed, shared): identical runs reused (the registry
    # runs these cfgs too); passing cfgs at _fv.pass_workers(), mutants and witnesses at one worker.
    done = _fv.tlc_completed(FV, f"{MODULE}_{cfg}.cfg", f"{MODULE}.tla", java=_java(), jar=jar,
                             workers=_fv.pass_workers() if cfg in PASSING else 1, timeout=timeout)
    out = done.output
    stats = re.findall(r"^(\d[\d,]*) states generated, (\d[\d,]*) distinct states found.*$", out, re.M)
    print(f"B14_TLC cfg={cfg} rc={done.returncode} stats={stats[-1] if stats else None} reused={int(done.reused)}")
    return out


def _cfg(name: str) -> str:
    return (FV / f"{MODULE}_{name}.cfg").read_text(encoding="utf-8")


def _listed(text: str, kind: str) -> list:
    return re.findall(rf"^{kind} (\w+)\s*$", text, re.M)


def _const(text: str, name: str) -> str:
    found = re.findall(rf"^\s*{name} = (.+?)\s*$", text, re.M)
    assert len(found) == 1, (name, found)
    return found[0]


# ------------------------------------------------------------------ static checks (no TLC)


def test_every_cfg_is_present_and_names_its_target() -> None:
    names = {p.name for p in FV.glob(f"{MODULE}_*.cfg")}
    want = {f"{MODULE}_{c}.cfg" for c in PASSING}
    want |= {f"{MODULE}_mutant_{m}__{inv}.cfg" for m, inv in MUTANT_CASES}
    want |= {f"{MODULE}_witness_{w}.cfg" for w in WITNESSES}
    assert names == want
    assert len(MUTANTS) == 15  # all 15 registered mutants
    for m, inv in MUTANT_CASES:
        text = _cfg(f"mutant_{m}__{inv}")
        assert _const(text, "MUTANT") == f'"{m}"'
        kind = "PROPERTY" if inv in LIVENESS else "INVARIANT"
        assert _listed(text, "INVARIANT") + _listed(text, "PROPERTY") == [inv]
        assert _listed(text, kind) == [inv]
    for wname, inv in WITNESSES.items():
        text = _cfg(f"witness_{wname}")
        assert _const(text, "MUTANT") == '"none"' and _listed(text, "INVARIANT") == [inv]
    for wname in ("full_buy_base", "full_sell_base", "full_buy_solana", "full_sell_solana"):
        assert _const(_cfg(f"witness_{wname}"), "Chains") == CHAIN_OF[wname.rsplit("_", 1)[1]]


def test_passing_cfgs_check_every_named_invariant_without_a_mutant() -> None:
    for name in ("base", "base_flip", "solana", "solana_flip", "both"):
        text = _cfg(name)
        assert _const(text, "MUTANT") == '"none"' and _const(text, "Chains") == CHAIN_OF[name]
        assert set(SAFETY) <= set(_listed(text, "INVARIANT")), name
        assert _listed(text, "PROPERTY") == []
    # Every 4.10 fault is enabled in some passing slice of each chain.
    for chain in ("base", "solana"):
        for budget in ("CrashBudget", "RebuildBudget", "KillBudget", "FlipBudget"):
            assert max(int(_const(_cfg(n), budget)) for n in (chain, f"{chain}_flip")) >= 1, (chain, budget)
    live = _cfg("live_base")
    assert _const(live, "MUTANT") == '"none"' and _listed(live, "PROPERTY") == list(LIVENESS)
    assert "SPECIFICATION LiveSpec" in live
    # Base carries the approval; Solana has none (4.10: constant HAS_APPROVAL).
    assert _const(_cfg("base"), "HAS_APPROVAL") == '{"base"}'
    assert _const(_cfg("base_flip"), "HAS_APPROVAL") == '{"base"}'
    assert _const(_cfg("solana"), "HAS_APPROVAL") == "{}" and _const(_cfg("solana_flip"), "HAS_APPROVAL") == "{}"
    assert _const(_cfg("both"), "HAS_APPROVAL") == '{"base"}'
    # model cfgs run with every gate enforced; "shadow" runs the shipped shape.
    for name in PASSING[:-1]:
        assert re.search(r"^\s*Enforced <- AllGates\s*$", _cfg(name), re.M), name
    shadow = _cfg("shadow")
    assert _const(shadow, "MUTANT") == '"none"' and _const(shadow, "Enforced") == '{"asset_known", "balance", "impact", "view_fresh"}'
    assert set(SAFETY) | set(SHADOW_ENFORCEMENT_INVARIANTS) <= set(_listed(shadow, "INVARIANT"))


def test_model_carries_the_typed_42_order() -> None:
    order = ("chain_open", "view_fresh", "asset_known", "balance", "gas_native", "quote_present", "impact",
             "quote_vs_mark", "slippage", "no_loss", "fee_ceiling", "bound_in_bytes", "preflight")
    src = (FV / f"{MODULE}.tla").read_text(encoding="utf-8")
    body = re.search(r"ORDER == <<(.*?)>>", src, re.S)
    assert body is not None
    assert tuple(re.findall(r'"(\w+)"', body.group(1))) == order
    assert re.search(r"^PRE == 9$", src, re.M)  # "Gates 1 to 9 ... run before any approval"
    for name in SAFETY + LIVENESS + SHADOW_ENFORCEMENT_INVARIANTS:
        assert re.search(rf"^{name} ==", src, re.M), name
    for m in MUTANTS:
        assert f'"{m}"' in src, m


# ------------------------------------------------------------------ TLC


@pytest.mark.parametrize("cfg", PASSING)
def test_model_passes(cfg: str, tmp_path: Path) -> None:
    out = tlc(cfg, tmp_path)
    assert "Model checking completed. No error has been found." in out, out[-3000:]


@pytest.mark.parametrize("mutant,invariant", MUTANT_CASES)
def test_mutant_fails_with_its_named_invariant(mutant: str, invariant: str, tmp_path: Path) -> None:
    out = tlc(f"mutant_{mutant}__{invariant}", tmp_path)
    if invariant in LIVENESS:  # the cfg checks this one PROPERTY only, so the violation is this one
        assert "Temporal properties were violated." in out, out[-3000:]
    else:
        assert f"Invariant {invariant} is violated." in out, out[-3000:]


@pytest.mark.parametrize("witness", sorted(WITNESSES))
def test_witness_is_reachable(witness: str, tmp_path: Path) -> None:
    out = tlc(f"witness_{witness}", tmp_path)
    assert f"Invariant {WITNESSES[witness]} is violated." in out, out[-3000:]


def test_jar_is_found_in_the_m0_lane_layout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The unit step wipes $HOME, so the jar must be found at the toolchain cache beside the lane's
    PATH java ($LANE_ROOT/bin/java, $LANE_ROOT/tla2tools.jar)."""
    lane = tmp_path / "m0_lane_root"
    (lane / "bin").mkdir(parents=True)
    real_java = shutil.which("java") or "/usr/bin/java"
    (lane / "bin" / "java").symlink_to(real_java)
    (lane / "tla2tools.jar").write_bytes(b"placeholder")
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("TLA_TOOLS_JAR", raising=False)
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)
    monkeypatch.setenv("PATH", f"{lane / 'bin'}:{os.environ.get('PATH', '')}")
    if (FV / "tla2tools.jar").is_file():
        pytest.fail("a jar inside the fv dir would mask the lane lookup")
    assert _jar() == lane / "tla2tools.jar"
