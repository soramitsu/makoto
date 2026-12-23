"""Validate three pilot designs and compare their normalized gaps on matched IDs."""

import argparse
import csv
import sys
from decimal import InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean

from cross_domain import BUDGETS, DIRECTIONS, average, outcomes, source_ids
from pilot import CONFIDENCE_METHODS, validate


DESIGNS = ("uniform", "paired", "sparse")
REFERENCES = ("uniform_fixed256", "uniform_fixed1024", "uniform_method",
              "static", "length", "confident")


def load(directory, sources):
    results, controls = {}, {}
    for design in DESIGNS:
        with (directory / f"{design}.csv").open(encoding="ascii") as data:
            results[design] = validate(
                csv.DictReader(data, strict=True), sources, confidence=True,
                decisions=directory / f"{design}-decisions.csv", design=design, controls=controls,
            )
    return results


def compare(results, names, direction, budget, design, method):
    rows = [results[design][i, direction, budget, method] for i in names]
    gap, exact, tail, *diagnostics = average(rows)
    metrics = [f"{v:.9f}" for v in (gap, exact, tail, *diagnostics)]
    if not diagnostics:
        metrics.extend([""] * 3)

    refs = [("uniform", m) for m in ("fixed256", "fixed1024", method)]
    family = method.split("_")[0]
    if family in ("same", "cross"):
        refs.extend((design, family + suffix) for suffix in ("", "_length", "_confident"))
    deltas, counts = [], []
    for source, reference in refs:
        paired = [
            row[0] - results[source][i, direction, budget, reference][0]
            for i, row in zip(names, rows)
        ]
        deltas.append(f"{mean(paired):.9f}")
        counts.extend(outcomes(paired))
    missing = len(REFERENCES) - len(refs)
    return [*metrics, *deltas, *([""] * missing), *counts, *([""] * (3 * missing))]


def summarize(sources, results):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        *"cohort direction budget design method n_ids gap_pct exact_pct tail_pct".split(),
        "switch_pct", "shuffled_gap_pct", "delta_vs_shuffled_pp",
        *(f"delta_vs_{ref}_pp" for ref in REFERENCES),
        *(f"{metric}_{ref}" for ref in REFERENCES for metric in ("wins", "ties", "losses")),
    ])
    cohorts = {c: list(groups) for c, groups in sources.items()}
    cohorts["seismic"] = cohorts["us"] + cohorts["nz"]
    tasks = list(product((*DIRECTIONS, "both"), (*BUDGETS, "all")))
    for cohort, names in cohorts.items():
        for (direction, budget), design, method in product(tasks, DESIGNS, CONFIDENCE_METHODS):
            writer.writerow([
                cohort, direction, budget, design, method, len(names),
                *compare(results, names, direction, budget, design, method),
            ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing the three benchmark and decision logs")
    args = parser.parse_args()
    try:
        data = source_ids()
        summarize(data, load(args.directory, data))
    except (csv.Error, ValueError, InvalidOperation, OSError) as error:
        sys.exit(f"pilot comparison: {error}")
