"""Proof registry conformance and TLC execution suite.

  * discovery: every tools/*_fv/ dir has exactly one PROOFS.tsv row; a new dir with no row fails,
    a row whose file is missing fails (checked on the real tree and on a planted tmp tree);
  * toolchain: no Java fails, no jar fails, an unpinned jar fails (never a skip);
  * TLC: every passing cfg passes, every mutant cfg is rejected by exactly its named invariant,
    every witness cfg is violated (its outcome is reachable). TLC really runs here.

The core models and the mutants each must reject are typed below so emptying a
PROOFS.tsv cell cannot quietly retire a proof.
"""
from __future__ import annotations

import contextlib
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _fv  # noqa: E402

TOOLS = _fv.TOOLS
ROWS = _fv.load_proofs()

# Typed core mutant matrix; not read from PROOFS.tsv.
T2_MUTANTS = {
    "kill_gate_fv": {"KillPresent_MC_mutant_lock_ignored.cfg": "SafetyS1",
                     "KillPresent_MC_mutant_always_present.cfg": "SafetyS2"},
    "executor_shim_fv": {"IsLiveMode_MC_mutant_kill_not_dominant.cfg": "SafetyS1",
                         "IsLiveMode_MC_mutant_config_exc_paper.cfg": "SafetyS3"},
    "withdraw_engine_fv": {"WithdrawKillSafety_MC_mutant_policy_before_kill.cfg": "SafetyS3"},
    "wave_2_composition_fv": {"KillExecutionSafety_MC_mutant_withdraw_ignores_kill.cfg": "CompS2",
                              "KillExecutionSafety_MC_mutant_mode_ignores_kill.cfg": "CompS1"},
    "wave5_cutover_fv": {"CutoverThreeState_mutant_silent_pre.cfg": "SafetyNoSilentPre",
                         "CutoverThreeState_MC_mutant_no_from_check.cfg": "SafetyIllegalRefuse"},
    "boot_canary_spine_fv": {"CanarySpine_MC_mutant_live_ignores_canary.cfg": "SafetyFailClosed",
                             "CanarySpine_MC_mutant_paper_blocked.cfg": "SafetyPaperMayContinue"},
}
# Core FV directories holding TLA+ models.
MAIN_FV_DIRS = {"boot_canary_spine_fv", "engine_config_write_gate_fv",
                "executor_shim_fv", "kill_gate_fv", "wave5_cutover_fv",
                "wave_2_composition_fv", "withdraw_engine_fv"}


@pytest.fixture(scope="module", autouse=True)
def _tlc_seconds_per_dir(request: pytest.FixtureRequest):
    """After this module: one TIMING-REPORT line per model dir with the TLC seconds its runs took here
    (label fv-dir:<dir>), printed past pytest's capture so it shows in -q output. Report-only (X-12)."""
    before = dict(_fv.TLC_SECONDS)
    yield
    capman = request.config.pluginmanager.getplugin("capturemanager")
    with capman.global_and_fixture_disabled() if capman else contextlib.nullcontext():
        print()
        spent = {d: s - before.get(d, 0.0) for d, s in sorted(_fv.TLC_SECONDS.items()) if s != before.get(d)}
        for d, seconds in spent.items():
            _fv.ci_timing.report(f"fv-dir:{d}", seconds)
        _fv.ci_timing.report("fv-dir:ALL", sum(spent.values()))


def _cases(kind: str) -> list:
    out = []
    for row in ROWS:
        if kind == "passing":
            out += [pytest.param(row.dir, cfg, None, id=f"{row.dir}:{cfg}") for cfg in row.passing]
        else:
            pairs = row.mutants if kind == "mutants" else row.witnesses
            out += [pytest.param(row.dir, cfg, inv, id=f"{row.dir}:{cfg}") for cfg, inv in pairs]
    return out


# --------------------------------------------------------------------------- discovery

def test_real_tree_registry_is_closed() -> None:
    assert _fv.registry_problems() == []


def test_every_main_dir_has_a_row() -> None:
    assert MAIN_FV_DIRS <= {row.dir for row in ROWS}
    assert MAIN_FV_DIRS <= set(_fv.discover_fv_dirs())


def test_t2_models_carry_their_typed_mutants() -> None:
    by_dir = {row.dir: dict(row.mutants) for row in ROWS}
    for d, want in T2_MUTANTS.items():
        assert {k: by_dir[d].get(k) for k in want} == want, d


def _planted_tree(tmp_path: Path) -> tuple[Path, Path]:
    """A copy of the real fv dirs and PROOFS.tsv under tmp_path/tools (the repo is tmp_path)."""
    tools = tmp_path / "tools"
    for d in _fv.discover_fv_dirs():
        shutil.copytree(TOOLS / d, tools / d)
    for row in ROWS:
        if row.model_based_test not in ("", "-"):
            dst = tmp_path / row.model_based_test
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text("# planted\n", encoding="utf-8")
    proofs = tmp_path / "PROOFS.tsv"
    shutil.copy2(_fv.PROOFS_TSV, proofs)
    return tools, proofs


def test_planted_copy_is_clean(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    assert _fv.registry_problems(tools, proofs) == []


def test_new_fv_dir_without_row_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    (tools / "x_fv").mkdir()
    (tools / "x_fv" / "X.tla").write_text("---- MODULE X ----\n====\n", encoding="utf-8")
    assert _fv.registry_problems(tools, proofs) == ["tools/x_fv/ has no PROOFS.tsv row"]


def test_empty_new_fv_dir_without_row_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    (tools / "x_fv").mkdir()
    assert _fv.registry_problems(tools, proofs) == ["tools/x_fv/ has no PROOFS.tsv row"]


def test_row_whose_cfg_is_missing_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    (tools / "kill_gate_fv" / "KillPresent_MC_mutant_lock_ignored.cfg").unlink()
    assert _fv.registry_problems(tools, proofs) == [
        "kill_gate_fv: mutant cfg KillPresent_MC_mutant_lock_ignored.cfg missing"]


def test_row_whose_spec_or_model_test_is_missing_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    (tools / "boot_canary_spine_fv" / "CanarySpine.tla").unlink()
    (tmp_path / "tools" / "tests" / "ci" / "unit" / "test_kill_gate_conformance.py").unlink()
    problems = _fv.registry_problems(tools, proofs)
    assert "boot_canary_spine_fv: spec CanarySpine.tla missing" in problems
    assert "kill_gate_fv: model_based_test tools/tests/ci/unit/test_kill_gate_conformance.py missing" in problems


def test_row_for_a_dir_not_on_disk_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    shutil.rmtree(tools / "withdraw_engine_fv")
    assert _fv.registry_problems(tools, proofs) == [
        "withdraw_engine_fv: PROOFS.tsv row names a directory that is not on disk"]


def test_model_row_without_mutant_or_deferral_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    lines = proofs.read_text(encoding="utf-8").splitlines()
    out = []
    for line in lines:
        cols = line.split("\t")
        if cols[0] == "withdraw_engine_fv":
            cols[3] = "-"
        out.append("\t".join(cols))
    proofs.write_text("\n".join(out) + "\n", encoding="utf-8")
    assert _fv.registry_problems(tools, proofs) == [
        "withdraw_engine_fv: no mutant cfg and the note does not start with MUTANT-DEFERRED:"]


def test_tla_in_a_no_model_row_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    (tools / "pbt_only_fv").mkdir()
    (tools / "pbt_only_fv" / "Dummy.tla").write_text("---- MODULE Dummy ----\n====\n", encoding="utf-8")
    with open(proofs, "a", encoding="utf-8") as fh:
        fh.write("pbt_only_fv\t-\t-\t-\t-\t-\t-\tNO-TLA-MODEL: planted test row\n")
    assert _fv.registry_problems(tools, proofs) == ["pbt_only_fv: holds a .tla but its row has no spec"]


def test_duplicate_row_fails(tmp_path: Path) -> None:
    tools, proofs = _planted_tree(tmp_path)
    text = proofs.read_text(encoding="utf-8")
    dup = next(ln for ln in text.splitlines() if ln.startswith("kill_gate_fv\t"))
    proofs.write_text(text + dup + "\n", encoding="utf-8")
    assert "kill_gate_fv: 2 PROOFS.tsv rows (want 1)" in _fv.registry_problems(tools, proofs)


def test_spec_for_picks_the_longest_matching_module() -> None:
    assert _fv.spec_for(TOOLS / "wave5_cutover_fv", "CutoverThreeState.cfg") == "CutoverThreeState.tla"
    assert _fv.spec_for(TOOLS / "wave5_cutover_fv", "CutoverThreeState_mutant_silent_pre.cfg") == "CutoverThreeState.tla"
    assert _fv.spec_for(TOOLS / "wave5_cutover_fv", "CutoverThreeState_MC_witness_advance.cfg") == "CutoverThreeState_MC.tla"


# --------------------------------------------------------------------------- toolchain (fails, never skips)

def test_no_java_on_path_fails(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    empty = tmp_path / "empty_bin"
    empty.mkdir()
    monkeypatch.setenv("PATH", str(empty))
    with pytest.raises(pytest.fail.Exception, match="java not found"):
        _fv.find_java()
    with pytest.raises(pytest.fail.Exception, match="java not found"):
        _fv.run(TOOLS / "kill_gate_fv", "KillPresent.cfg")


def test_no_java_by_injected_lookup_fails() -> None:
    with pytest.raises(pytest.fail.Exception, match="java not found"):
        _fv.run(TOOLS / "kill_gate_fv", "KillPresent.cfg", which=lambda name: None)


def test_no_jar_fails(tmp_path: Path) -> None:
    model = tmp_path / "m_fv"
    model.mkdir()
    with pytest.raises(pytest.fail.Exception, match="tla2tools.jar not found"):
        _fv.find_jar(model, environ={"HOME": str(tmp_path / "home")}, which=lambda name: None)


def test_unpinned_jar_fails(tmp_path: Path) -> None:
    fake = tmp_path / "tla2tools.jar"
    fake.write_bytes(b"not the pinned jar")
    with pytest.raises(pytest.fail.Exception, match="not the pinned"):
        _fv.find_jar(None, environ={"TLA_TOOLS_JAR": str(fake), "HOME": str(tmp_path)}, which=lambda name: None)


def test_jar_found_in_the_toolchain_cache_layout(tmp_path: Path) -> None:
    """When $HOME is empty, the pinned jar is cached beside $CACHE/bin/java without resolving symlinks."""
    lane = tmp_path / "lane"
    (lane / "bin").mkdir(parents=True)
    jre_java = tmp_path / "jre" / "bin" / "java"
    jre_java.parent.mkdir(parents=True)
    jre_java.write_text("", encoding="utf-8")
    real = _fv.find_jar(None)
    shutil.copyfile(real, lane / "tla2tools.jar")
    java = lane / "bin" / "java"
    java.symlink_to(jre_java)
    got = _fv.find_jar(tmp_path / "nofv", environ={"HOME": str(tmp_path / "home")},
                       which=lambda name: str(java) if name == "java" else None)
    assert got == lane / "tla2tools.jar"


def test_runs_leave_no_junk_in_the_tree() -> None:
    before = {p for p in (TOOLS / "kill_gate_fv").rglob("*")}
    with _fv.reuse_disabled():  # this test is about what a real TLC run leaves behind: never a reused result
        _fv.expect_pass(TOOLS / "kill_gate_fv", "KillPresent.cfg")
        _fv.expect_violation(TOOLS / "kill_gate_fv", "KillPresent_MC_mutant_lock_ignored.cfg", "SafetyS1")
    assert {p for p in (TOOLS / "kill_gate_fv").rglob("*")} == before


def test_expect_violation_rejects_a_wrong_invariant() -> None:
    with pytest.raises(AssertionError):
        _fv.expect_violation(TOOLS / "kill_gate_fv", "KillPresent_MC_mutant_lock_ignored.cfg", "SafetyS2")
    with pytest.raises(AssertionError):
        _fv.expect_violation(TOOLS / "kill_gate_fv", "KillPresent.cfg", "SafetyS1")


# --------------------------------------------------------------------------- TLC

@pytest.mark.parametrize("d,cfg,_inv", _cases("passing"))
def test_passing_cfg_passes(d: str, cfg: str, _inv: None) -> None:
    _fv.expect_pass(TOOLS / d, cfg)


@pytest.mark.parametrize("d,cfg,inv", _cases("mutants"))
def test_mutant_is_rejected_by_its_named_invariant(d: str, cfg: str, inv: str) -> None:
    text = (TOOLS / d / cfg).read_text(encoding="utf-8")
    assert "CONSTANT" in text and ("<-" in text or "=" in text), f"{cfg} overrides nothing"
    _fv.expect_violation(TOOLS / d, cfg, inv)


@pytest.mark.parametrize("d,cfg,inv", _cases("witnesses"))
def test_witness_is_reachable(d: str, cfg: str, inv: str) -> None:
    _fv.expect_witness(TOOLS / d, cfg, inv)


def test_mutant_matrix_covers_the_six_t2_models() -> None:
    ids = {(d, cfg) for d, cfg, _ in (p.values for p in _cases("mutants"))}
    for d, want in T2_MUTANTS.items():
        assert {(d, cfg) for cfg in want} <= ids, d
