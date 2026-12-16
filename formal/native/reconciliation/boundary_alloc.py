#!/usr/bin/env python3
"""Inject real null returns into the pinned caller in a separate Rust process.

Use a trusted checkout and --run pointing at the retained delta-run. Only
the fresh probe is executed. The measured executable has no observer, and
its allocator traffic need not be identical. Counts cover Rust requests
inside projection::record, excluding allocator metadata and system calls.
"""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "crates/makoto-cgen/benchmarks/reconciliation"))
import projection

PROBE = "6bd477140d015e7f823be9e805a7458cf98d370001720fe29b465a7df7785966"
LIMIT = 65_535
MAX = (1 << 64) - 1
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)


def _cases():
    # A defect index equal to len is unreachable. Allocation ordinals
    # start at 1, with 0 meaning no injection.
    for n, width in ((1, 1), (3, LIMIT), (23, 7), (1_000_000, LIMIT)):
        for fail in range(1, 9):
            yield n, width, n, fail
        yield n, width, n, 0
    for width in (1, LIMIT):
        yield 0, width, 0, 1
    for width in (0, LIMIT + 1, MAX):
        yield 23, width, 23, 1
    for defect in (0, 6, 7, 8, 14, 21, 22):
        yield 23, 7, defect, 0
    for defect in (LIMIT - 1, LIMIT, LIMIT + 1, 999_999):
        yield 1_000_000, LIMIT, defect, 0


def _case(n, width, defect, fail):
    valid = 1 <= width <= LIMIT
    capacity = min(n, width) if valid else 0
    failed = capacity > 0 and fail > 0
    attempts = (fail or 8) if capacity else 0
    requests = [(capacity * w, w) for w in WIDTHS[:attempts]]
    released = attempts - int(failed)
    peak = sum(size for size, _ in requests[:released])
    k = defect if valid and not failed else 0
    code = int(k < n) if valid else 7
    reads = min(n, (k // width + 1) * width) if valid and not failed else 0
    # Every even receipt is maintenance. Every odd one is a payment.
    # The opening ledger forces carries across the 64-bit limb boundary.
    payments, maintenance = k // 2, (k + 1) // 2
    totals = [1 + maintenance, MAX + maintenance * 5, 2 * MAX + maintenance * 2,
              3 * MAX + maintenance * 3, 4 + payments,
              5 * MAX + payments * 11, 6 * MAX + payments * 7]
    outcome = ["err", "err"] if failed else [k, code]
    fields = [*outcome, reads, *totals, released, *(x for pair in requests for x in pair)]
    record = {"len": n, "width": width, "defect": defect if defect < n else None,
              "fail_on_request": fail or None, "requests": attempts, "released": released,
              "peak_requested_bytes": peak, "reads": reads,
              "accepted": None if failed else k, "code": None if failed else code}
    return record, " ".join(map(str, fields))


def _lines(rows):
    return ("\n".join(rows) + "\n").encode("ascii")


def _prepare(delta_run):
    files = projection.sources(delta_run)
    probe = Path(__file__).with_suffix(".rs").read_bytes()
    projection.require(projection.digest(probe) == PROBE, "different allocation probe")
    # Replace just the program entry point in this temporary build. Use
    # the benchmark compiler, target, flags, object check and projection.rs.
    files["projection_run.rs"] = probe
    records, lines = zip(*(_case(*args) for args in _cases()))
    output = _lines(lines)
    failures = sum(c["code"] is None for c in records)
    report = {
        "probe_sha256": PROBE, "projection_sha256": projection.digest(files["projection.rs"]),
        "object_sha256": projection.oracle.OBJECT, "rustc": projection.oracle.RUSTC,
        "host": projection.oracle.HOST, "stdout_sha256": projection.digest(output),
        "failures": failures, "normal_returns": len(records) - failures,
        "max_peak_requested_bytes": max(c["peak_requested_bytes"] for c in records),
        "column_bytes": list(WIDTHS), "cases": list(records),
    }
    return report, files, output


def expected(delta_run):
    """Offline prediction of the complete report, including all output bytes."""
    return _prepare(delta_run)[0]


def check(delta_run):
    report, files, output = _prepare(delta_run)
    inputs = _lines(" ".join(map(str, args)) for args in _cases())
    with TemporaryDirectory(prefix="boundary-alloc-") as tmp:
        program = projection.compile_in(Path(tmp), files)
        actual = subprocess.check_output([program], input=inputs)
    projection.require(actual == output, "different allocation trace, receipt reads or totals")
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path, required=True)
    args = p.parse_args()
    sys.stdout.buffer.write(projection.encode(check(args.run)))
