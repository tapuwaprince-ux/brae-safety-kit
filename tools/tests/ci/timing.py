"""Same-job relative timing and an injectable fake clock (plan B17 section 7.9, rule X-12).

A time limit in a test is an injected clock, a measure taken in the same job,
or a report. It is never a wall-clock literal that fails the run.

- ``relative(candidate, control, rounds)`` runs the two callables interleaved in
  the same process, flips their order every round, and returns the ratio of the
  median candidate time to the median control time together with one sign per
  round (+1 candidate slower, -1 candidate faster, 0 equal). It prints one
  ``TIMING-RELATIVE`` line. It is report-only. The one gate it offers,
  ``slower_every_round``, holds no time literal.
- ``scaling(fn, n, rounds)`` is the capacity form: ``fn(2n)`` against ``fn(n)``.
- ``compare_samples`` builds the same result from timings a test already took
  (for example per-call latencies collected inside threads).
- ``reference_workload`` is the fixed control used where no natural control
  exists: deterministic CPU work whose size is a count, not a time.
- ``report(label, seconds)`` prints a single reading as ``TIMING-REPORT``.
- CLI for shell smokes: ``timing.py report <label> <seconds>`` and
  ``timing.py compare <label> <candidate_csv> <control_csv>`` (seconds per
  round, comma-separated; the latter is ``compare_samples``). Both exit 0.
- ``FakeClock`` is the injected clock: ``monotonic``/``time``/``perf_counter``
  read it, ``sleep`` and ``advance`` move it. ``as_time_module()`` returns an
  object that can replace a module's ``time`` attribute; every other ``time``
  attribute falls through to the real module.

Standard library only; Python 3.12 compatible. Importable by path from a smoke:
``sys.path.append(str(TOOLS / "tests" / "ci")); import timing as ci_timing``.
"""
from __future__ import annotations

import hashlib
import statistics
import sys
import time as _real_time
from dataclasses import dataclass, field
from typing import Any, Callable, Optional, Sequence, TextIO

__all__ = [
    "FakeClock",
    "Relative",
    "compare_samples",
    "reference_workload",
    "relative",
    "report",
    "scaling",
]

REFERENCE_UNITS = 2000


def _sign(candidate: float, control: float) -> int:
    if candidate > control:
        return 1
    if candidate < control:
        return -1
    return 0


@dataclass(frozen=True)
class Relative:
    """Result of one same-job comparison. Report-only unless a caller gates on
    ``slower_every_round``."""

    label: str
    candidate_s: tuple[float, ...]
    control_s: tuple[float, ...]
    signs: tuple[int, ...]
    ratio: Optional[float]
    candidate_result: Any = field(default=None, compare=False, repr=False)
    control_result: Any = field(default=None, compare=False, repr=False)

    @property
    def rounds(self) -> int:
        return len(self.signs)

    @property
    def slower_every_round(self) -> bool:
        """True only if the candidate was slower than the control in every round."""
        return bool(self.signs) and all(s > 0 for s in self.signs)

    def sign_text(self) -> str:
        return "".join({1: "+", -1: "-", 0: "="}[s] for s in self.signs)

    def line(self) -> str:
        ratio = "nan" if self.ratio is None else f"{self.ratio:.3f}"
        cand = statistics.median(self.candidate_s) if self.candidate_s else float("nan")
        ctrl = statistics.median(self.control_s) if self.control_s else float("nan")
        return (
            f"TIMING-RELATIVE label={self.label} ratio={ratio} signs={self.sign_text()} "
            f"rounds={self.rounds} candidate_median_s={cand:.6f} control_median_s={ctrl:.6f} "
            f"slower_every_round={self.slower_every_round} (report-only)"
        )


def _ratio(candidate_s: Sequence[float], control_s: Sequence[float]) -> Optional[float]:
    if not candidate_s or not control_s:
        return None
    ctrl = statistics.median(control_s)
    if ctrl <= 0:
        return None
    return statistics.median(candidate_s) / ctrl


def compare_samples(
    candidate_s: Sequence[float],
    control_s: Sequence[float],
    *,
    label: str = "",
    emit: bool = True,
    out: Optional[TextIO] = None,
) -> Relative:
    """Relative result from timings already taken in this job.

    Samples are paired by index for the per-round signs; the ratio uses all
    samples (median over median).
    """
    cand = tuple(float(x) for x in candidate_s)
    ctrl = tuple(float(x) for x in control_s)
    signs = tuple(_sign(a, b) for a, b in zip(cand, ctrl))
    res = Relative(label=label, candidate_s=cand, control_s=ctrl, signs=signs, ratio=_ratio(cand, ctrl))
    if emit:
        print(res.line(), file=out or sys.stdout, flush=True)
    return res


def _timed(fn: Callable[[], Any], clock: Callable[[], float]) -> tuple[Any, float]:
    t0 = clock()
    value = fn()
    return value, clock() - t0


def relative(
    candidate: Callable[[], Any],
    control: Callable[[], Any],
    rounds: int = 3,
    *,
    label: str = "",
    clock: Optional[Callable[[], float]] = None,
    emit: bool = True,
    out: Optional[TextIO] = None,
) -> Relative:
    """Run candidate and control interleaved, ``rounds`` times each, same job.

    The order flips every round (candidate first on even rounds) so warm-up
    favours neither. Returns ratio = median(candidate) / median(control) and
    the per-round signs. Prints one line. Never raises on the measurement.
    """
    if rounds < 1:
        raise ValueError("rounds must be >= 1")
    read = clock or _real_time.perf_counter
    cand: list[float] = []
    ctrl: list[float] = []
    cand_value: Any = None
    ctrl_value: Any = None
    for index in range(rounds):
        if index % 2 == 0:
            cand_value, a = _timed(candidate, read)
            ctrl_value, b = _timed(control, read)
        else:
            ctrl_value, b = _timed(control, read)
            cand_value, a = _timed(candidate, read)
        cand.append(a)
        ctrl.append(b)
    res = compare_samples(cand, ctrl, label=label, emit=False)
    res = Relative(
        label=res.label,
        candidate_s=res.candidate_s,
        control_s=res.control_s,
        signs=res.signs,
        ratio=res.ratio,
        candidate_result=cand_value,
        control_result=ctrl_value,
    )
    if emit:
        print(res.line(), file=out or sys.stdout, flush=True)
    return res


def scaling(
    fn: Callable[[int], Any],
    n: int,
    rounds: int = 3,
    *,
    label: str = "",
    clock: Optional[Callable[[], float]] = None,
    emit: bool = True,
    out: Optional[TextIO] = None,
) -> Relative:
    """Capacity form: candidate ``fn(2n)`` against control ``fn(n)``, same job.

    A ratio near 1 means the cost does not grow with n; near 2 linear; well
    above 2 super-linear. Report-only.
    """
    if n < 1:
        raise ValueError("n must be >= 1")
    return relative(
        lambda: fn(2 * n),
        lambda: fn(n),
        rounds,
        label=label or f"scaling n={n} vs 2n={2 * n}",
        clock=clock,
        emit=emit,
        out=out,
    )


def reference_workload(units: int = REFERENCE_UNITS) -> str:
    """Deterministic CPU work: ``units`` chained sha256 digests. Size is a count."""
    digest = b"brae-safety-timing-reference"
    for _ in range(max(1, int(units))):
        digest = hashlib.sha256(digest).digest()
    return digest.hex()


def report(label: str, seconds: float, *, out: Optional[TextIO] = None) -> float:
    """Print one reading. Report-only: never compared with anything."""
    print(f"TIMING-REPORT label={label} seconds={float(seconds):.6f} (report-only)", file=out or sys.stdout, flush=True)
    return float(seconds)


class FakeClock:
    """Injected clock. Nothing moves it but ``advance`` and ``sleep``."""

    def __init__(self, start: float = 1000.0) -> None:
        self.now = float(start)
        self.sleeps: list[float] = []
        self.reads = 0

    def __call__(self) -> float:
        self.reads += 1
        return self.now

    def monotonic(self) -> float:
        return self()

    def perf_counter(self) -> float:
        return self()

    def time(self) -> float:
        return self()

    def monotonic_ns(self) -> int:
        return int(self() * 1_000_000_000)

    def advance(self, seconds: float) -> float:
        if seconds < 0:
            raise ValueError("a clock does not run backwards")
        self.now += float(seconds)
        return self.now

    def sleep(self, seconds: float) -> None:
        seconds = max(0.0, float(seconds))
        self.sleeps.append(seconds)
        self.now += seconds

    def as_time_module(self) -> "_FakeTimeModule":
        return _FakeTimeModule(self)


class _FakeTimeModule:
    """Stands in for a module's ``time`` attribute. Clock reads and sleep go to
    the fake clock; anything else (strftime, gmtime, ...) is the real module."""

    def __init__(self, clock: FakeClock) -> None:
        self._clock = clock

    def monotonic(self) -> float:
        return self._clock.monotonic()

    def perf_counter(self) -> float:
        return self._clock.perf_counter()

    def time(self) -> float:
        return self._clock.time()

    def monotonic_ns(self) -> int:
        return self._clock.monotonic_ns()

    def sleep(self, seconds: float) -> None:
        self._clock.sleep(seconds)

    def __getattr__(self, name: str) -> Any:
        return getattr(_real_time, name)


def _csv_seconds(text: str) -> list[float]:
    return [float(part) for part in text.replace(" ", ",").split(",") if part.strip()]


def main(argv: Optional[Sequence[str]] = None) -> int:
    """CLI for shell smokes. Report-only: a readable call always exits 0.

    ``timing.py report <label> <seconds>``
    ``timing.py compare <label> <candidate_csv> <control_csv>``
    """
    args = list(sys.argv[1:] if argv is None else argv)
    if len(args) == 3 and args[0] == "report":
        try:
            seconds = float(args[2])
        except ValueError:
            print(f"TIMING-REPORT label={args[1]} seconds=unreadable value={args[2]!r} (report-only)")
            return 0
        report(args[1], seconds)
        return 0
    if len(args) == 4 and args[0] == "compare":
        try:
            cand = _csv_seconds(args[2])
            ctrl = _csv_seconds(args[3])
        except ValueError:
            print(
                f"TIMING-RELATIVE label={args[1]} ratio=nan unreadable candidate={args[2]!r} "
                f"control={args[3]!r} (report-only)"
            )
            return 0
        compare_samples(cand, ctrl, label=args[1])
        return 0
    print(
        "usage: timing.py report <label> <seconds> | timing.py compare <label> <candidate_csv> <control_csv>",
        file=sys.stderr,
    )
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
