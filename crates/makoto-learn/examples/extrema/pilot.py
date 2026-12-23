"""Validate pilot-conditioned stride results on stdin and compare paired gaps by ID."""

import argparse
import csv
import math
import sys
from collections import Counter, defaultdict
from decimal import Decimal, InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean

from cross_domain import BUDGETS, DIRECTIONS, HEADER, average, expected, outcomes, source_ids


STRIDES = (16, 32, 64, 128, 256, 512, 1024, 2048)
FIXED = {f"fixed{s}": f"2/8-{s}rows" for s in STRIDES}
STATIC = ("refined", *FIXED, "same", "cross")
METHODS = (*STATIC, "same_pilot", "cross_pilot")
REFERENCES = ("fixed64", "fixed256", "fixed1024", "same", "cross", "refined")
PROPOSALS = {
    "same_confident": "same_pilot",
    "same_length_confident": "same_length",
    "cross_confident": "cross_pilot",
    "cross_length_confident": "cross_length",
}
CONFIDENCE_METHODS = (*METHODS, "same_length", "cross_length", *PROPOSALS)
CONFIDENCE_REFERENCES = (*REFERENCES, "same_pilot", "cross_pilot", "same_length", "cross_length")


def parse_schedule(method, schedule, seeds):
    """Return any shared fixed schedule and any conditional choice counts."""
    if method not in STATIC:
        prefix, _, fields = schedule.partition("=")
        bins = fields.split("|")
        if prefix != "2/8-counts" or len(bins) != len(STRIDES) or not all(
            n.isascii() and n.isdigit() for n in bins
        ):
            raise ValueError(f"invalid pilot histogram for {method}")
        counts = list(map(int, bins))
        if sum(counts) != seeds:
            raise ValueError(f"pilot counts do not sum to the seed count for {method}")
        if seeds in counts:
            return f"2/8-{STRIDES[counts.index(seeds)]}rows", counts
        return None, counts
    if method in ("same", "cross"):
        valid = schedule in FIXED.values()
    else:
        valid = schedule == FIXED.get(method, "6/8-1rows")
    if not valid:
        raise ValueError(f"invalid schedule for {method}")
    return schedule, None


def check_decisions(path, sources, schedules, conditional, seeds, design=None):
    """Verify the two-standard-error rule for every draw in an optional log."""
    pending = set(conditional)
    predictions = {}
    lengths = {}
    grid = {0} | {1 << level for level in range(12)}
    with path.open(encoding="ascii") as f:
        reader = csv.DictReader(f, strict=True)
        if reader.fieldnames != "cohort id station direction budget method strides proposals gains errors lengths".split():
            raise ValueError("invalid decision log header")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError(f"wrong decision columns on line {reader.line_num}")
            name, station = row["id"], row["station"]
            d, b, method = row["direction"], int(row["budget"]), row["method"]
            trace = name, station, d, b
            key = *trace, method
            if key not in pending or name not in sources.get(row["cohort"], {}):
                raise ValueError(f"unexpected or duplicate decision row for {key}")
            pending.remove(key)
            train, counts, *_ = conditional[key]
            baseline = schedules[train, d, b, method.split("_")[0]]
            static = STRIDES[list(FIXED.values()).index(baseline)]
            columns = [row[k] for k in ("proposals", "gains", "errors", "lengths")]
            # A guard may suppress a switch but must leave the prediction unchanged.
            proposal = *trace, PROPOSALS.get(method, method)
            if predictions.setdefault(proposal, columns) != columns:
                raise ValueError(f"inconsistent prediction for {key}")
            # The length is estimated before any fitted weights are applied.
            if "_length" in method and lengths.setdefault(trace, row["lengths"]) != row["lengths"]:
                raise ValueError(f"correlation lengths differ between fits for {trace}")
            values = [v.split("|") for v in (row["strides"], *columns)]
            if any(len(v) != seeds for v in values):
                raise ValueError(f"incorrect decision count for {key}")
            hist = Counter(map(int, values[0]))
            if [hist[s] for s in STRIDES] != counts:
                raise ValueError(f"incorrect decision histogram for {key}")
            for stride, candidate, gain, error, length in zip(*values):
                gain, error, length = map(float, (gain, error, length))
                if not all(math.isfinite(x) and x >= 0 for x in (gain, error, length)):
                    raise ValueError(f"invalid prediction diagnostics for {key}")
                if int(candidate) not in STRIDES or ("_length" not in method and length):
                    raise ValueError(f"invalid proposal or correlation length for {key}")
                if design is not None and length not in grid:
                    raise ValueError(f"off-grid correlation length for {key}")
                accept = method not in PROPOSALS or gain > 2 * error
                if int(stride) != (int(candidate) if accept else static):
                    raise ValueError(f"incorrect confidence decision for {key}")
    if pending:
        raise ValueError(f"missing {len(pending)} decision rows")


def validate(reader, sources, confidence=False, decisions=None, design=None, controls=None):
    if design not in (None, "uniform", "paired", "sparse"):
        raise ValueError(f"unknown pilot design {design}")
    if reader.fieldnames != HEADER:
        raise ValueError(f"expected CSV header {','.join(HEADER)}")
    methods = CONFIDENCE_METHODS if confidence else METHODS
    pending = expected(sources, STATIC)
    # The conditional and static versions have identical train/test splits.
    pending.update({
        (*key[:-1], method): spec
        for key, spec in pending.items() if key[-1] in ("same", "cross")
        for method in methods if method.startswith(key[-1] + "_")
    })
    schedules, repeated, conditional = {}, {}, {}
    stations = defaultdict(list)
    seeds = None
    for row in reader:
        if None in row or None in row.values():
            raise ValueError("incorrect number of columns")
        name, station = row["id"], row["station"]
        direction, budget, method = row["direction"], int(row["budget"]), row["method"]
        key = row["cohort"], name, station, direction, budget, method
        if key not in pending:
            raise ValueError(f"unexpected or duplicate result {key}")
        length, train = pending.pop(key)
        ids = row["train_ids"].split("|")
        if set(ids) != train or len(ids) != len(train):
            raise ValueError(f"wrong training IDs for {key}")
        if int(row["len"]) != length or int(row["calls"]) != budget:
            raise ValueError(f"invalid length or calls for {key}")
        if seeds is None:
            seeds = int(row["seeds"])
        if seeds <= 0 or int(row["seeds"]) != seeds or int(row["median_ns"]) < 0:
            raise ValueError(f"invalid seed count or timing for {key}")
        schedule = row["schedule"]
        if design is not None and method != "refined":
            # Reuse the stride and histogram checks after verifying the design.
            prefix = design + "-"
            if not schedule.startswith(prefix):
                raise ValueError(f"expected {design} schedule for {key}")
            schedule = "2/8-" + schedule[len(prefix):]
        schedule, counts = parse_schedule(method, schedule, seeds)
        if method in ("same", "cross"):
            fit = train, direction, budget, method
            if schedules.setdefault(fit, schedule) != schedule:
                raise ValueError(f"inconsistent fitted schedule for {key}")
        scores = [Decimal(row[k]) for k in ("mean_gap", "gap_pct", "exact_pct", "tail_pct")]
        raw, gap, exact, tail = scores
        if not all(s.is_finite() for s in scores) or not (
            raw >= 0 and 0 <= gap <= 100 and 0 <= exact <= tail <= 100
        ):
            raise ValueError(f"invalid gap or hit rate for {key}")
        # Refinement uses the same uniform pilot in every design. Check
        # seed counts and scores per trace before averaging over stations.
        if controls is not None and method == "refined":
            control = seeds, *scores
            if controls.setdefault(key, control) != control:
                raise ValueError(f"inconsistent seed count or refinement control for {key}")
        # Mixed histograms do not identify which seed chose which stride.
        if schedule is not None:
            search = name, station, direction, budget, schedule
            if repeated.setdefault(search, scores) != scores:
                raise ValueError(f"inconsistent scores for {search}")
        if counts is None:
            stations[name, direction, budget, method].append((gap, exact, tail))
        else:
            conditional[name, station, direction, budget, method] = train, counts, gap, exact, tail
    if pending:
        raise ValueError(f"missing {len(pending)} results, including {min(pending)}")
    if decisions is not None:
        check_decisions(decisions, sources, schedules, conditional, seeds, design)

    # Permuting stride choices across seeds gives every seed the same
    # marginal distribution. Weight the fixed scores on this trace before
    # pooling stations, so differences between traces cannot bias the result.
    for (name, station, direction, budget, method), values in conditional.items():
        train, counts, gap, exact, tail = values
        baseline = schedules[train, direction, budget, method.split("_")[0]]
        if method in PROPOSALS:
            # Gating can only move choices back to the fitted static stride.
            trace = name, station, direction, budget
            proposed = conditional[(*trace, PROPOSALS[method])][1]
            for stride, before, after in zip(FIXED.values(), proposed, counts):
                if stride != baseline and after > before:
                    raise ValueError(f"gating increased {stride} for {trace} {method}")
        unchanged = counts[list(FIXED.values()).index(baseline)]
        switch = Decimal(100) * (seeds - unchanged) / seeds
        shuffled = sum(
            n * repeated[name, station, direction, budget, stride][1]
            for n, stride in zip(counts, FIXED.values())
        ) / seeds
        stations[name, direction, budget, method].append(
            (gap, exact, tail, switch, shuffled, gap - shuffled)
        )

    # Each event gets one vote regardless of station count. Average tasks
    # within the ID before computing the aggregate paired wins and losses.
    means = {key: average(rows) for key, rows in stations.items()}
    for groups in sources.values():
        for name, method in product(groups, methods):
            for direction in DIRECTIONS:
                means[name, direction, "all", method] = average(
                    means[name, direction, b, method] for b in BUDGETS
                )
            for budget in (*BUDGETS, "all"):
                means[name, "both", budget, method] = average(
                    means[name, d, budget, method] for d in DIRECTIONS
                )
    return means


def summarize(sources, means, confidence=False):
    methods = CONFIDENCE_METHODS if confidence else METHODS
    references = CONFIDENCE_REFERENCES if confidence else REFERENCES
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        *"cohort direction budget method n_ids gap_pct exact_pct tail_pct".split(),
        *(f"delta_vs_{ref}_pp" for ref in references),
        *(f"{metric}_{ref}" for ref in references for metric in ("wins", "ties", "losses")),
        "switch_pct", "shuffled_gap_pct", "delta_vs_shuffled_pp",
    ])
    cohorts = {c: list(groups) for c, groups in sources.items()}
    cohorts["seismic"] = cohorts["us"] + cohorts["nz"]
    tasks = [*product(DIRECTIONS, (*BUDGETS, "all")), ("both", "all")]
    for cohort, names in cohorts.items():
        for (direction, budget), method in product(tasks, methods):
            rows = [means[i, direction, budget, method] for i in names]
            deltas = [
                [r[0] - means[i, direction, budget, ref][0] for i, r in zip(names, rows)]
                for ref in references
            ]
            gap, exact, tail, *diagnostics = average(rows)
            scores = [gap, exact, tail, *map(mean, deltas)]
            writer.writerow([
                cohort, direction, budget, method, len(names), *(f"{s:.9f}" for s in scores),
                *(n for delta in deltas for n in outcomes(delta)),
                *([f"{s:.9f}" for s in diagnostics] or ["", "", ""]),
            ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--confidence", action="store_true", help="compare gated pilot strategies")
    parser.add_argument("--decisions", type=Path, help="check every draw in the confidence decision log")
    args = parser.parse_args()
    if args.decisions and not args.confidence:
        parser.error("--decisions requires --confidence")
    reader = csv.DictReader(sys.stdin, strict=True)
    try:
        data = source_ids()
        summarize(data, validate(reader, data, args.confidence, args.decisions), args.confidence)
    except (csv.Error, ValueError, InvalidOperation, OSError) as error:
        sys.exit(f"pilot CSV line {reader.line_num}: {error}")
