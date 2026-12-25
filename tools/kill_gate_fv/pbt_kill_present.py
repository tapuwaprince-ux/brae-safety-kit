#!/usr/bin/env python3
"""Hypothesis property-based test for kill_gate.is_kill_present()."""
from __future__ import annotations

import os
import sys
from unittest.mock import patch

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if TOOLS not in sys.path:
    sys.path.insert(0, TOOLS)

from hypothesis import given, settings, strategies as st


@given(kill_file=st.booleans(), kill_lock=st.booleans())
@settings(max_examples=1000, deadline=None, database=None)
def test_kill_present_exhaustive(kill_file: bool, kill_lock: bool) -> None:
    import kill_gate as kg

    def _lexists(path: object) -> bool:
        name = os.path.basename(str(path))
        if name == "KILL":
            return kill_file
        if name == "KILL.lock":
            return kill_lock
        return False

    with patch.dict(os.environ, {"KILL_GATE_LEGACY_ROOTS": "", "BRAE_SAFETY_KILL_OPTIONAL_ROOTS": ""}):
        with patch.object(kg.os.path, "lexists", _lexists):
            # kill_gate uses os.path.lexists (dangling symlink = present)
            result = kg.is_kill_present()
    expected = kill_file or kill_lock
    assert result is expected, f"S1/S2 fail kill={kill_file} lock={kill_lock} got={result}"


def run_pbt() -> None:
    test_kill_present_exhaustive()  # type: ignore[call-arg]


if __name__ == "__main__":
    run_pbt()
    print("PASS pbt_kill_present (Hypothesis max_examples=1000)")
