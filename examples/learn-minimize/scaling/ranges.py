"""Validate and summarize the integer first-hit benchmark using only the standard library."""

import argparse
import csv
import gzip
import sys
from collections import defaultdict
from pathlib import Path

ARCHIVE = Path(__file__).with_name("ranges") / "trials.csv.gz"
WIDTHS = ("8", "16", "32", "48", "64", "128")
LINES = ("distance", "wells", "needle")
BLOCKS = ("ridge8", "terraces8", "wells8")
SOLVERS = ("Makoto", "Random")
TARGETS = (50, 90, 99)
CASES = 64
BUDGET = 256


def read_trials(data):
    """Require both policies on every shift, with the same exact integer targets."""
    trials = {}
    starts = {}
    for row in csv.DictReader(data):
        family, bits, solver = row["family"], row["bits"], row["solver"]
        case = family, bits, int(row["instance"])
        target = int(row["target_pct"])
        key = *case, solver, target
        initial, ceiling, best = (int(row[k]) for k in ("initial", "at_most", "best"))
        calls = int(row["calls"])
        hit = int(row["first_hit"]) if row["first_hit"] else None
        if key in trials or starts.setdefault(case, initial) != initial:
            raise ValueError(f"duplicate or mismatched trial {key}")
        if not (0 < initial < 2**128 and 0 <= best <= initial
                and ceiling == initial * (100 - target) // 100):
            raise ValueError(f"invalid cost or ceiling for {key}")
        if int(row["budget"]) != BUDGET or not 1 <= calls <= BUDGET:
            raise ValueError(f"invalid budget or calls for {key}")
        if hit != (calls if best <= ceiling else None) or (hit is None and calls != BUDGET):
            raise ValueError(f"inconsistent first hit for {key}")
        trials[key] = calls, hit, best

    expected = {(family, bits, i, solver, target)
                for bits in (*WIDTHS, "mixed")
                for family in (BLOCKS if bits == "mixed" else LINES + BLOCKS)
                for i in range(1, CASES + 1) for solver in SOLVERS for target in TARGETS}
    if trials.keys() != expected:
        raise ValueError("incomplete or unexpected range matrix")
    for case, initial in starts.items():
        for solver in SOLVERS:
            previous_calls, previous_best = 1, initial
            for target in TARGETS:
                calls, _, best = trials[(*case, solver, target)]
                # If the previous winner already suffices, or we ran out of
                # calls, a stricter ceiling must return the same observation.
                satisfied = previous_best * 100 <= initial * (100 - target)
                if (calls < previous_calls or best > previous_best
                        or (calls == previous_calls and best != previous_best)
                        or (calls > previous_calls and satisfied)):
                    raise ValueError(f"inconsistent target sequence for {case} {solver}")
                previous_calls, previous_best = calls, best
    return trials


def summarize(trials):
    groups = defaultdict(list)
    for (family, bits, _, solver, target), (calls, hit, _) in trials.items():
        for group in [(family, bits), (family, "all"), ("all", bits), ("all", "all")]:
            groups[(*group, target, solver)].append((calls, hit))
    order = ("all", *WIDTHS, "mixed")
    for key in sorted(groups, key=lambda k: (k[0], order.index(k[1]), k[2:])):
        results = groups[key]
        hits = [hit for _, hit in results if hit is not None]
        mean = sum(calls for calls, _ in results) / len(results)
        yield (*key, len(results), sum(h <= 16 for h in hits), sum(h <= 64 for h in hits),
               len(hits), len(results) - len(hits), f"{mean:.2f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, default=ARCHIVE,
                        help="trial CSV, optionally gzipped, or - for standard input")
    path = parser.parse_args().file
    if str(path) == "-":
        trials = read_trials(sys.stdin)
    else:
        with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as data:
            trials = read_trials(data)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("family", "bits", "target_pct", "solver", "cases", "hits16", "hits64",
                     "hits256", "misses", "mean_calls"))
    writer.writerows(summarize(trials))


if __name__ == "__main__":
    main()
