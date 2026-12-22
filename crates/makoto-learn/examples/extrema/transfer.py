"""Validate extrema transfer CSV from stdin and summarize paired gaps by ID."""

import argparse
import csv
import sys
from collections import defaultdict
from decimal import Decimal, InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean


DOMAINS = {"kepler": "astronomy", "parkfield": "seismology", "eeg": "neuroscience"}
METHODS = "uniform stratified refined lag region combined tiebreak".split()
MULTISCALE_METHODS = "refined tuned fixed multiscale".split()
HEADER = (
    "domain fold split id train_ids len direction budget method seeds calls "
    "mean_gap gap_pct exact_pct tail_pct median_ns region_feature"
).split()
EPSILON = Decimal("1e-8")


def expected_rows(multiscale=False):
    """Reconstruct fold membership from source file order, independent of the log."""
    expected = {}
    methods = MULTISCALE_METHODS if multiscale else METHODS
    domains = ("kepler", "eeg") if multiscale else DOMAINS
    for domain in domains:
        source = Path(__file__).parent / "data" / DOMAINS[domain] / "cohort" / "series.csv"
        with source.open(encoding="ascii") as data:
            lengths = {line.partition(",")[0]: line.count(",") for line in data}
        folds = ["0", "1", "2", "3"]
        if domain == "parkfield":
            folds.append("array")
        for fold in folds:
            if fold == "array":
                train = {name for name in lengths if name.startswith("NSMN")}
            else:
                train = {name for i, name in enumerate(lengths) if i % 4 != int(fold)}
            for name, length in lengths.items():
                split = "train" if name in train else "test"
                for direction, budget, method in product(["Min", "Max"], [64, 256, 512], methods):
                    key = (domain, fold, name, direction, budget, method)
                    expected[key] = length, split, train
    return expected


def validate(reader, multiscale=False):
    header = HEADER[:-1] + ["schedule"] if multiscale else HEADER
    if reader.fieldnames != header:
        raise ValueError(f"expected CSV header {','.join(header)}")
    pending = expected_rows(multiscale)
    schedules = {}
    groups = defaultdict(lambda: defaultdict(list))
    seeds = None
    for row in reader:
        if None in row or None in row.values():
            raise ValueError("incorrect number of columns")
        domain, fold, name = row["domain"], row["fold"], row["id"]
        direction, budget, method = row["direction"], int(row["budget"]), row["method"]
        key = domain, fold, name, direction, budget, method
        if key not in pending:
            raise ValueError(f"unexpected or duplicate result {key}")
        length, split, train = pending.pop(key)
        ids = row["train_ids"].split("|")
        if row["split"] != split or set(ids) != train or len(ids) != len(train):
            raise ValueError(f"wrong split or training IDs for {key}")
        if multiscale:
            # A single frozen schedule must cover both training and held-out IDs.
            fit = domain, fold, direction, budget, method
            schedule = row["schedule"]
            if not schedule.strip() or schedules.setdefault(fit, schedule) != schedule:
                raise ValueError(f"missing or inconsistent schedule for {key}")
        if int(row["len"]) != length or int(row["calls"]) != budget:
            raise ValueError(f"invalid length or calls for {key}")
        if seeds is None:
            seeds = int(row["seeds"])
        if seeds <= 0 or int(row["seeds"]) != seeds:
            raise ValueError(f"invalid or inconsistent seed count for {key}")
        scores = [Decimal(row[k]) for k in ("mean_gap", "gap_pct", "exact_pct", "tail_pct")]
        raw, gap, exact, tail = scores
        if not all(s.is_finite() for s in scores) or not (
            raw >= 0 and 0 <= gap <= 100 and 0 <= exact <= tail <= 100
        ):
            raise ValueError(f"invalid gap or hit rate for {key}")
        scheme = "array" if fold == "array" else "cv"
        groups[domain, scheme, split, direction, budget, method][name].append((gap, exact, tail))
        # Compare the same array stations with and without nearby training sites.
        if domain == "parkfield" and scheme == "cv" and split == "test" and name.startswith("UPSAR"):
            groups[domain, "cv-upsar", split, direction, budget, method][name].append((gap, exact, tail))
    if pending:
        raise ValueError(f"missing {len(pending)} results, including {next(iter(pending))}")

    # One vote per ID. Training IDs have three observations in cross-validation.
    return average_per_id(groups)


def average_per_id(groups):
    return {
        key: {name: tuple(map(mean, zip(*rows))) for name, rows in members.items()}
        for key, members in groups.items()
    }


def overview(groups):
    """Average both directions and all three budgets before pairing by ID."""
    pooled = defaultdict(lambda: defaultdict(list))
    for (domain, scheme, split, _, _, method), members in groups.items():
        for name, scores in members.items():
            pooled[domain, scheme, split, "both", "all", method][name].append(scores)
    return average_per_id(pooled)


def summarize(groups):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        "domain scheme split direction budget method n_ids gap_pct exact_pct tail_pct "
        "delta_vs_refined_pp wins ties losses".split()
    )
    for key, members in sorted(groups.items()):
        reference = groups[(*key[:-1], "refined")]
        # Negative differences in percentage points favor the current method.
        deltas = [scores[0] - reference[name][0] for name, scores in members.items()]
        wins = sum(d < -EPSILON for d in deltas)
        losses = sum(d > EPSILON for d in deltas)
        scores = [*map(mean, zip(*members.values())), mean(deltas)]
        ties = len(members) - wins - losses
        writer.writerow([*key, len(members), *(f"{s:.9f}" for s in scores), wins, ties, losses])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--multiscale", action="store_true",
        help="validate the four-method multiscale comparison on Kepler and EEG",
    )
    parser.add_argument(
        "--overview", action="store_true",
        help="average the six direction and budget combinations for each recording",
    )
    args = parser.parse_args()
    reader = csv.DictReader(sys.stdin, strict=True)
    try:
        results = validate(reader, args.multiscale)
        summarize(overview(results) if args.overview else results)
    except (csv.Error, ValueError, InvalidOperation) as error:
        sys.exit(f"transfer CSV line {reader.line_num}: {error}")
