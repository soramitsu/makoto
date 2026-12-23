"""Select refinement policies on training recordings and compare them on held-out IDs."""

import argparse
import csv
import sys
from collections import defaultdict
from decimal import InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean

from cross_domain import BUDGETS, DIRECTIONS, average, outcomes, source_ids
from online import FIXED, validate


MATCHED = {
    "local256": "fixed256", "local1024": "fixed1024",
    "coverage256": "even256", "coverage1024": "even1024",
}
SELECTED = ("online", "matched", "control", "fixed")
METHODS = (*SELECTED, "fixed256", "fixed1024")
REFERENCES = METHODS[1:]


def folds(sources):
    for cohort in ("kepler", "eeg"):
        names = list(sources[cohort])
        for fold in range(4):
            train = [name for i, name in enumerate(names) if i % 4 != fold]
            yield cohort, train, names[fold::4]
    us = list(sources["us"])
    for held in us:
        yield "us", [name for name in us if name != held], [held]
    yield "nz", us, list(sources["nz"])


def select(sources, training):
    """Rank by mean training ID gap, breaking exact ties by method name."""
    choices = {}
    for cohort, train, held in folds(sources):
        for direction, budget in product(DIRECTIONS, BUDGETS):
            def best(methods):
                return min(
                    (mean(training[i, direction, budget, m][0] for i in train), m)
                    for m in methods
                )[1]

            adaptive = best(MATCHED)
            policies = (adaptive, MATCHED[adaptive], best(MATCHED.values()), best(FIXED))
            for name in held:
                choices[cohort, name, direction, budget] = train, policies
    return choices


def summarize(sources, choices, test):
    # Score each frozen choice separately before pooling directions or budgets.
    pooled = defaultdict(list)
    for (_, name, direction, budget), (_, policies) in choices.items():
        for label, policy in zip(METHODS, (*policies, "fixed256", "fixed1024")):
            scores = test[name, direction, budget, policy][:3]
            for d, b in product((direction, "both"), (budget, "all")):
                pooled[name, d, b, label].append(scores)
    means = {k: average(rows) for k, rows in pooled.items()}
    cohorts = {c: list(groups) for c, groups in sources.items()}
    cohorts["seismic"] = cohorts["us"] + cohorts["nz"]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        *"cohort direction budget method n_ids gap_pct exact_pct tail_pct".split(),
        *(f"delta_vs_{ref}_pp" for ref in REFERENCES),
        *(f"{metric}_{ref}" for ref in REFERENCES for metric in ("wins", "ties", "losses")),
    ])
    for cohort, names in cohorts.items():
        for d, b, method in product((*DIRECTIONS, "both"), (*BUDGETS, "all"), METHODS):
            rows = [means[i, d, b, method] for i in names]
            deltas = [
                [r[0] - means[i, d, b, ref][0] for i, r in zip(names, rows)]
                for ref in REFERENCES
            ]
            scores = [*average(rows), *map(mean, deltas)]
            writer.writerow([
                cohort, d, b, method, len(names), *(f"{s:.9f}" for s in scores),
                *(n for delta in deltas for n in outcomes(delta)),
            ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("training", type=Path, help="training CSV, seeds 1000–1100")
    parser.add_argument("--choices", type=Path, help="write the training IDs and selected policies")
    args = parser.parse_args()
    try:
        sources = source_ids()
        train_sources = {c: ids for c, ids in sources.items() if c != "nz"}
        with args.training.open(encoding="ascii") as data:
            training = validate(csv.DictReader(data, strict=True), train_sources, seeds=101, first_seed=1000)
        choices = select(sources, training)
        test = validate(csv.DictReader(sys.stdin, strict=True), sources, seeds=101)
        if args.choices:
            with args.choices.open("w", encoding="ascii", newline="") as out:
                writer = csv.writer(out, lineterminator="\n")
                writer.writerow(["cohort", "id", "direction", "budget", "train_ids", *SELECTED])
                for key, (train, policies) in choices.items():
                    writer.writerow([*key, "|".join(train), *policies])
        summarize(sources, choices, test)
    except (csv.Error, ValueError, InvalidOperation, OSError) as error:
        sys.exit(f"online fit CSV: {error}")
