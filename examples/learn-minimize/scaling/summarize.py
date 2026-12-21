"""Check paired trials and summarize hit rates. Uses just the standard library."""

import argparse
import csv
import gzip
import itertools
import math
import statistics
import sys
from collections import defaultdict
from pathlib import Path

SOLVERS = ("Makoto", "AMM", "L-SRTDE", "diag-CMA", "Subplex", "Random")
CHECKPOINTS = (64, 128, 256, 512, 1024)
TARGETS = (50, 90, 99)
ARCHIVE = Path(__file__).with_name("trials.csv.gz")


def remaining(row):
    optimum = float(row["fopt"])
    return (float(row["best"]) - optimum) / (float(row["f0"]) - optimum)


def check_trial(row):
    calls, budget = int(row["calls"]), int(row["budget"])
    if not (1 <= calls <= budget and float(row["f0"]) > float(row["fopt"])):
        raise ValueError(f"invalid gap or call count in {row}")
    gaps = {n: float(row[f"gap{n}"]) for n in CHECKPOINTS if n <= budget}
    if budget in gaps and not math.isclose(gaps[budget], remaining(row)):
        raise ValueError(f"final value disagrees with checkpoint in {row}")
    gaps[budget] = remaining(row)
    previous_gap = 1.
    for gap in gaps.values():
        if not -1e-10 <= gap <= previous_gap:
            raise ValueError(f"nonmonotone gap in {row}")
        previous_gap = gap
    previous, elapsed = 2, 0
    for target in TARGETS:
        hit, us = row[f"n{target}"], row[f"us{target}"]
        if bool(hit) != bool(us):
            raise ValueError(f"unpaired hit in {row}")
        if hit:
            if not (previous <= int(hit) <= calls and elapsed <= int(us) <= int(row["duration_us"])):
                raise ValueError(f"invalid first hit in {row}")
            elapsed = int(us)
        previous = int(hit) if hit else math.inf
        for n, gap in gaps.items():
            if (previous <= n) != (gap <= (100 - target) / 100):
                raise ValueError(f"inconsistent checkpoint in {row}")


def read_trials(path, full=False, scaled=False):
    rows = {}
    starts = {}
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as data:
        for row in csv.DictReader(data):
            check_trial(row)
            case = tuple(int(row[k]) for k in ("d", "f", "instance"))
            if int(row["budget"]) != (16 * case[0] // 5 if scaled else 1024):
                raise ValueError(f"wrong budget for {case}, check --scaled")
            start = row["f0"], row["fopt"], row["seed"]
            key = (*case, row["solver"])
            if key in rows or starts.setdefault(case, start) != start:
                raise ValueError(f"duplicate or mismatched trial {key}")
            rows[key] = row
    expected = (set(itertools.product((20, 40, 80, 160, 320, 640), range(1, 25), range(11, 16)))
                if full else set(starts))
    if not rows or rows.keys() != {(*case, s) for case in expected for s in SOLVERS}:
        raise ValueError("incomplete set of trials")
    return rows


def summarize(rows, functions):
    groups = defaultdict(list)
    for (d, f, _, solver), row in rows.items():
        if f in functions:
            groups[d, solver].append(row)
    for (d, solver), trials in sorted(groups.items()):
        budget = int(trials[0]["budget"])
        for target in TARGETS:
            calls = [int(r[f"n{target}"]) for r in trials if r[f"n{target}"]]
            times = [int(r[f"us{target}"]) for r in trials if r[f"us{target}"]]
            result = dict(d=d, solver=solver, target=target, cases=len(trials),
                          budget=budget, hits=len(calls))
            for n in CHECKPOINTS:
                result[f"hits{n}"] = sum(c <= n for c in calls) if n <= budget else ""
            result["hits_by_d"] = sum(c <= d for c in calls)
            for ms in (10, 100, 1000):
                result[f"hits{ms}ms"] = sum(t <= 1000 * ms for t in times)
            # First budget at which at least half of *all* cases have hit.
            middle = (len(trials) - 1) // 2
            result["half_calls"] = sorted(calls)[middle] if len(calls) > middle else ""
            result["half_ms"] = sorted(times)[middle] / 1000 if len(times) > middle else ""
            result["median_pct_closed"] = round(100 * (1 - statistics.median(
                remaining(r) for r in trials)), 2)
            result["median_run_ms"] = statistics.median(int(r["duration_us"]) for r in trials) / 1000
            yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path)
    parser.add_argument("--scaled", action="store_true", help="Use 3.2 calls per dimension")
    parser.add_argument("--functions", nargs="+", type=int, choices=range(1, 25), default=range(1, 25))
    parser.add_argument("--partial", action="store_true", help="Allow a subset of complete cases")
    args = parser.parse_args()
    archive = ARCHIVE.with_name("scaled.csv.gz") if args.scaled else ARCHIVE
    rows = read_trials(args.file or archive, full=not args.partial, scaled=args.scaled)
    for i, result in enumerate(summarize(rows, args.functions)):
        if not i:
            writer = csv.DictWriter(sys.stdout, fieldnames=list(result), lineterminator="\n")
            writer.writeheader()
        writer.writerow(result)


if __name__ == "__main__":
    main()
