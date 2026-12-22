"""Validate cross-domain search results and compare paired gaps per held-out ID."""

import argparse
import csv
import sys
from collections import defaultdict
from decimal import Decimal, InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean


HEADER = (
    "cohort id station len train_ids direction budget method seeds calls "
    "mean_gap gap_pct exact_pct tail_pct schedule median_ns"
).split()
SOURCES = {
    "kepler": ("astronomy/cohort", 16, 16),
    "eeg": ("neuroscience/cohort", 20, 20),
    "us": ("seismology/events", 16, 41),
    "nz": ("seismology/geonet", 12, 36),
}
DIRECTIONS = ("Min", "Max")
BUDGETS = (64, 256, 512)
METHODS = ("refined", "cross", "same", "native")
EPSILON = Decimal("1e-8")


def learned_schedules(limit):
    return {
        f"{pilot}/8-{1 << k}rows"
        for pilot in (1, 2, 4, 6, 7)
        for k in range(limit.bit_length())
    }


STRIDE_LIMITS = (128, 256, 512, 1024, 2048)
STRIDE_SCHEDULES = {
    "refined": {"6/8-1rows"},
    "same": learned_schedules(64),
    "cross": learned_schedules(64),
    **{
        f"{family}{cap}": learned_schedules(cap)
        for family in ("same", "cross")
        for cap in STRIDE_LIMITS
    },
    **{f"fixed{s}": {f"2/8-{s}rows"} for s in (16, 32, 64, *STRIDE_LIMITS)},
}


def source_ids():
    """Recover the original fold order and station membership from the recordings."""
    sources = {}
    seen = set()
    for cohort, (folder, count, records) in SOURCES.items():
        groups = defaultdict(dict)
        with (Path(__file__).parent / "data" / folder / "series.csv").open(encoding="ascii") as f:
            for line in f:
                if cohort in ("us", "nz"):
                    name, station, _, values = line.split(",", 3)
                else:
                    name, values = line.split(",", 1)
                    station = "-"
                if not name or name in seen or not station or station in groups[name]:
                    raise ValueError(f"missing or duplicate source ID {name}/{station}")
                groups[name][station] = values.count(",") + 1
        if len(groups) != count or sum(map(len, groups.values())) != records:
            raise ValueError(f"unexpected cohort size for {cohort}")
        seen.update(groups)
        sources[cohort] = groups
    return sources


def expected(sources, methods=METHODS):
    pending = {}
    for cohort, groups in sources.items():
        # NZ is reserved for external testing. Only US events can supply training data.
        domain = "us" if cohort == "nz" else cohort
        cross = frozenset(i for c in ("kepler", "eeg", "us") if c != domain for i in sources[c])
        for index, (name, stations) in enumerate(groups.items()):
            if domain == "us":
                same = frozenset(sources["us"]) - {name}
            else:
                same = frozenset(i for j, i in enumerate(groups) if j % 4 != index % 4)
            train = {"refined": {"-"}, "fixed": {"-"}, "cross": cross, "same": same, "native": same}
            for station, direction, budget, method in product(stations, DIRECTIONS, BUDGETS, methods):
                key = cohort, name, station, direction, budget, method
                pending[key] = stations[station], train[method.rstrip("0123456789")]
    return pending


def average(rows):
    return tuple(map(mean, zip(*rows)))


def validate(reader, sources, strides=False):
    if reader.fieldnames != HEADER:
        raise ValueError(f"expected CSV header {','.join(HEADER)}")
    methods = STRIDE_SCHEDULES if strides else METHODS
    pending = expected(sources, methods)
    schedules = {}
    repeated = {}
    stations = defaultdict(list)
    seeds = None
    for row in reader:
        if None in row or None in row.values():
            raise ValueError("incorrect number of columns")
        name = row["id"]
        direction, budget, method = row["direction"], int(row["budget"]), row["method"]
        key = row["cohort"], name, row["station"], direction, budget, method
        if key not in pending:
            raise ValueError(f"unexpected or duplicate result {key}")
        length, train = pending.pop(key)
        ids = row["train_ids"].split("|")
        if set(ids) != train or len(ids) != len(train):
            raise ValueError(f"wrong training IDs for {key}")
        fit = frozenset(train), direction, budget, method
        schedule = row["schedule"]
        if strides and schedule not in STRIDE_SCHEDULES[method]:
            raise ValueError(f"invalid stride schedule for {key}")
        if not schedule.strip() or schedules.setdefault(fit, schedule) != schedule:
            raise ValueError(f"missing or inconsistent schedule for {key}")
        if int(row["len"]) != length or int(row["calls"]) != budget:
            raise ValueError(f"invalid length or calls for {key}")
        if seeds is None:
            seeds = int(row["seeds"])
        if seeds <= 0 or int(row["seeds"]) != seeds or int(row["median_ns"]) < 0:
            raise ValueError(f"invalid seed count or timing for {key}")
        scores = [Decimal(row[k]) for k in ("mean_gap", "gap_pct", "exact_pct", "tail_pct")]
        raw, gap, exact, tail = scores
        if not all(s.is_finite() for s in scores) or not (
            raw >= 0 and 0 <= gap <= 100 and 0 <= exact <= tail <= 100
        ):
            raise ValueError(f"invalid gap or hit rate for {key}")
        if strides:
            # Labels can coincide on a schedule. Their probes and scores
            # must then agree on this recording for the matched seeds.
            search = name, row["station"], direction, budget, schedule
            if repeated.setdefault(search, scores) != scores:
                raise ValueError(f"inconsistent scores for {search}")
        stations[name, direction, budget, method].append((gap, exact, tail))
    if pending:
        raise ValueError(f"missing {len(pending)} results, including {min(pending)}")
    if strides:
        # Each nested grid only adds one new stride. Its winner must use
        # that stride or reproduce the previous fit, including its pilot.
        for (ids, direction, budget, family), previous in schedules.items():
            if family not in ("cross", "same"):
                continue
            for cap in STRIDE_LIMITS:
                method = f"{family}{cap}"
                current = schedules[ids, direction, budget, method]
                if current != previous and not current.endswith(f"-{cap}rows"):
                    raise ValueError(f"unexpected schedule change for {direction} {budget} {method}")
                previous = current

    # Pool stations first, then search tasks within each ID before pairing.
    means = {key: average(rows) for key, rows in stations.items()}
    for groups in sources.values():
        for name, method in product(groups, methods):
            for direction in DIRECTIONS:
                means[name, direction, "all", method] = average(
                    means[name, direction, b, method] for b in BUDGETS
                )
            means[name, "both", "all", method] = average(
                means[name, d, "all", method] for d in DIRECTIONS
            )
    return means


def outcomes(deltas):
    wins = sum(d < -EPSILON for d in deltas)
    losses = sum(d > EPSILON for d in deltas)
    return wins, len(deltas) - wins - losses, losses


def summarize(sources, means, strides=False):
    methods = STRIDE_SCHEDULES if strides else METHODS
    refs = (
        ("fixed64", "fixed256", "fixed1024", "refined", "cross", "same")
        if strides else ("refined", "same", "native")
    )
    paired = refs if strides else refs[:2]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        *"cohort direction budget method n_ids gap_pct exact_pct tail_pct".split(),
        *(f"delta_vs_{ref}_pp" for ref in refs),
        *(f"{metric}_{ref}" for ref in paired for metric in ("wins", "ties", "losses")),
    ])
    cohorts = {c: list(groups) for c, groups in sources.items()}
    cohorts["seismic"] = cohorts["us"] + cohorts["nz"]
    tasks = [*product(DIRECTIONS, (*BUDGETS, "all")), ("both", "all")]
    for cohort, names in cohorts.items():
        for (direction, budget), method in product(tasks, methods):
            rows = [means[i, direction, budget, method] for i in names]
            deltas = {
                ref: [r[0] - means[i, direction, budget, ref][0] for i, r in zip(names, rows)]
                for ref in refs
            }
            scores = [*average(rows), *map(mean, deltas.values())]
            writer.writerow([
                cohort, direction, budget, method, len(names), *(f"{s:.9f}" for s in scores),
                *(n for ref in paired for n in outcomes(deltas[ref])),
            ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strides", action="store_true", help="compare initial stride limits")
    args = parser.parse_args()
    reader = csv.DictReader(sys.stdin, strict=True)
    try:
        data = source_ids()
        summarize(data, validate(reader, data, args.strides), args.strides)
    except (csv.Error, ValueError, InvalidOperation, OSError) as error:
        sys.exit(f"cross-domain CSV line {reader.line_num}: {error}")
