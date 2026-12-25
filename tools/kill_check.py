#!/usr/bin/env python3
"""kill_check: single-command CLI for every fail-closed KILL reader.

Prints nothing. Exits by ``kill_gate.is_kill_present()``:

    0  KILL absent under every root the gate checks (clear)
    1  KILL present, or the gate failed closed (a root missing, unresolvable,
       not a directory or unsearchable; a dangling sentinel symlink)
    2  the gate itself could not be loaded or raised (treat as present)

Any non-zero exit means "do not proceed". A shell reader writes:

    if ! python3 "$ROOT/tools/kill_check.py"; then refuse; fi

so that a missing interpreter, a crash, or a killed process also refuses.

The gate decides which roots count (``BRAE_SAFETY_KIT_ROOT`` plus any roots in
``KILL_GATE_LEGACY_ROOTS``, optional only when listed in
``BRAE_SAFETY_KILL_OPTIONAL_ROOTS``) and which sentinels count (``KILL`` and
``KILL.lock``). This command adds no rule of its own, never creates or removes
a sentinel, and accepts no arguments.
"""
from __future__ import annotations

import contextlib
import io
import logging
import sys
from pathlib import Path

EXIT_CLEAR = 0
EXIT_KILL = 1
EXIT_GATE_ERROR = 2


@contextlib.contextmanager
def _quiet_gate_logger():
    """The gate logs CRITICAL on fail-closed paths; this command prints nothing.

    The logger's state is restored afterwards, so an in-process caller keeps its
    own handlers and propagation.
    """
    logger = logging.getLogger("kill_gate")
    handler = logging.NullHandler()
    saved = logger.propagate
    logger.addHandler(handler)
    logger.propagate = False
    try:
        yield
    finally:
        logger.removeHandler(handler)
        logger.propagate = saved


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args:
        # No flags: a reader cannot ask for a different verdict. Unknown input refuses.
        return EXIT_GATE_ERROR
    tools = str(Path(__file__).resolve().parent)
    if tools not in sys.path:
        sys.path.insert(0, tools)
    sink = io.StringIO()
    try:
        with _quiet_gate_logger(), contextlib.redirect_stdout(sink), contextlib.redirect_stderr(sink):
            import kill_gate

            present = kill_gate.is_kill_present()
    except BaseException:  # noqa: BLE001 - any failure refuses
        return EXIT_GATE_ERROR
    if present is True:
        return EXIT_KILL
    if present is False:
        return EXIT_CLEAR
    return EXIT_GATE_ERROR


if __name__ == "__main__":
    raise SystemExit(main())
