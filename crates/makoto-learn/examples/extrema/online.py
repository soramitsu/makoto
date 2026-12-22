"""Validate online refinement results on stdin and compare matched recording IDs."""

import argparse
import csv
import sys
from collections import defaultdict
from decimal import Decimal, InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean

from cross_domain import BUDGETS, DIRECTIONS, HEADER, average, outcomes, source_ids
from pilot import FIXED


COUNTERS = ("updates", "estimates", "changes")
CONTROLS = {"refined": "6/8-1rows", **FIXED}
STARTS = {f"{policy}{s}": s for policy in ("local", "coverage", "even") for s in (256, 1024)}
SCHEDULES = {**CONTROLS, **{m: f"2/8-{m}" for m in STARTS}}
REFERENCES = ("fixed256", "fixed1024", "matched", "refined", "best_fixed", "even")


def key(row):
    return (row["cohort"], row["id"], row["station"], row["direction"],
            int(row["budget"]), row["method"])


def scores(row):
    return tuple(Decimal(row[k]) for k in ("mean_gap", "gap_pct", "exact_pct", "tail_pct"))


def baseline(path):
    """Read the uniform controls without comparing timing or schedule labels."""
    controls = {}
    with path.open(encoding="ascii") as data:
        reader = csv.DictReader(data, strict=True)
        if reader.fieldnames != HEADER:
            raise ValueError("invalid uniform baseline header")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError("incorrect number of baseline columns")
            if row["method"] not in CONTROLS:
                continue
            k = key(row)
            if k in controls or row["train_ids"] != "-" or int(row["calls"]) != k[4]:
                raise ValueError(f"invalid or duplicate baseline control for {k}")
            controls[k] = int(row["len"]), int(row["seeds"]), scores(row)
    return controls


def validate(reader, sources, controls=None, *, seeds=None, first_seed=None):
    header = [*HEADER, *COUNTERS, "mean_length"]
    if first_seed is not None:
        header.append("first_seed")
    if reader.fieldnames != header:
        raise ValueError(f"expected CSV header {','.join(header)}")
    pending = {
        (cohort, name, station, direction, budget, method): stations[station]
        for cohort, groups in sources.items()
        for name, stations in groups.items()
        for station, direction, budget, method in product(stations, DIRECTIONS, BUDGETS, SCHEDULES)
    }
    records = defaultdict(list)
    for row in reader:
        if None in row or None in row.values():
            raise ValueError("incorrect number of columns")
        k = key(row)
        _, name, _, direction, budget, method = k
        if k not in pending:
            raise ValueError(f"unexpected or duplicate result {k}")
        length = pending.pop(k)
        if row["train_ids"] != "-" or row["schedule"] != SCHEDULES[method]:
            raise ValueError(f"unexpected training IDs or schedule for {k}")
        if int(row["len"]) != length or int(row["calls"]) != budget:
            raise ValueError(f"invalid length or calls for {k}")
        if seeds is None:
            seeds = int(row["seeds"])
        if seeds <= 0 or int(row["seeds"]) != seeds or int(row["median_ns"]) < 0:
            raise ValueError(f"invalid seed count or timing for {k}")
        if first_seed is not None and int(row["first_seed"]) != first_seed:
            raise ValueError(f"incorrect first seed for {k}")
        values = scores(row)
        raw, gap, exact, tail = values
        if not all(v.is_finite() for v in values) or not (
            raw >= 0 and 0 <= gap <= 100 and 0 <= exact <= tail <= 100
        ):
            raise ValueError(f"invalid gap or hit rate for {k}")
        if controls is not None and method in CONTROLS:
            if controls.pop(k, None) != (length, seeds, values):
                raise ValueError(f"missing or changed uniform control for {k}")
        updates, estimates, changes = (int(row[field]) for field in COUNTERS)
        scale = Decimal(row["mean_length"])
        if not 0 <= changes <= estimates <= updates <= seeds * (budget - budget // 4):
            raise ValueError(f"invalid update counts for {k}")
        if not scale.is_finite() or scale < 0 or bool(estimates) != bool(scale):
            raise ValueError(f"inconsistent correlation length for {k}")
        if updates and (method in CONTROLS or method.startswith("even")):
            raise ValueError(f"unexpected online updates for {k}")
        rates = tuple(Decimal(n) / seeds for n in (updates, estimates, changes))
        records[name, direction, budget, method].append((gap, exact, tail, *rates, scale * rates[1]))
    if pending:
        raise ValueError(f"missing {len(pending)} results, including {min(pending)}")
    if controls:
        raise ValueError(f"unexpected uniform baseline control {min(controls)}")

    # Average stations within each earthquake, then tasks within each ID.
    means = {k: average(rows) for k, rows in records.items()}
    for groups in sources.values():
        for name, method in product(groups, SCHEDULES):
            for budget in BUDGETS:
                means[name, "both", budget, method] = average(
                    means[name, d, budget, method] for d in DIRECTIONS
                )
            for direction in (*DIRECTIONS, "both"):
                means[name, direction, "all", method] = average(
                    means[name, direction, b, method] for b in BUDGETS
                )
    return means


def summarize(sources, means):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        *"cohort direction budget method n_ids gap_pct exact_pct tail_pct".split(),
        *(f"{c}_per_seed" for c in COUNTERS), "mean_length", "best_fixed",
        *(f"delta_vs_{ref}_pp" for ref in REFERENCES),
        *(f"{metric}_{ref}" for ref in REFERENCES for metric in ("wins", "ties", "losses")),
    ])
    cohorts = {c: list(groups) for c, groups in sources.items()}
    cohorts["seismic"] = cohorts["us"] + cohorts["nz"]
    for cohort, names in cohorts.items():
        for direction, budget in product((*DIRECTIONS, "both"), (*BUDGETS, "all")):
            groups = {m: [means[i, direction, budget, m] for i in names] for m in SCHEDULES}
            # One retrospective winner per cohort and task, never per test ID.
            best = min(FIXED, key=lambda m: mean(row[0] for row in groups[m]))
            for method, rows in groups.items():
                *metrics, weighted_length = average(rows)
                estimates = metrics[4]
                metrics.append(weighted_length / estimates if estimates else Decimal(0))
                refs = {"best_fixed": best, "matched": None, "even": None}
                if method in STARTS:
                    refs["matched"] = f"fixed{STARTS[method]}"
                if method.startswith("coverage"):
                    refs["even"] = f"even{STARTS[method]}"
                deltas, counts = [], []
                for label in REFERENCES:
                    ref = refs.get(label, label)
                    if ref is None:
                        deltas.append("")
                        counts.extend([""] * 3)
                    else:
                        paired = [a[0] - b[0] for a, b in zip(rows, groups[ref])]
                        deltas.append(f"{mean(paired):.9f}")
                        counts.extend(outcomes(paired))
                writer.writerow([
                    cohort, direction, budget, method, len(names),
                    *(f"{v:.9f}" for v in metrics), best, *deltas, *counts,
                ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, help="compare controls with a prior uniform.csv")
    args = parser.parse_args()
    reader = csv.DictReader(sys.stdin, strict=True)
    try:
        data = source_ids()
        controls = baseline(args.baseline) if args.baseline else None
        summarize(data, validate(reader, data, controls))
    except (csv.Error, ValueError, InvalidOperation, OSError) as error:
        sys.exit(f"online CSV line {reader.line_num}: {error}")
