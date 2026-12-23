"""Validate held-out earthquake results on stdin and give each event one vote."""

import argparse
import csv
import sys
from collections import defaultdict
from decimal import Decimal, InvalidOperation
from itertools import product
from pathlib import Path
from statistics import mean


HEADER = (
    "split event station hz len train_events direction budget method seeds calls "
    "mean_gap gap_pct exact_pct tail_pct schedule median_ns"
).split()
METHODS = "uniform stratified refined lag region combined tiebreak tuned fixed multiscale".split()
DIRECTIONS = ("Min", "Max")
BUDGETS = (64, 256, 512)
EPSILON = Decimal("1e-8")


def recordings():
    """Read event membership and station metadata independently of the benchmark."""
    sources = {}
    root = Path(__file__).parent / "data" / "seismology"
    for split, folder in [("us", "events"), ("nz", "geonet")]:
        events = defaultdict(dict)
        with (root / folder / "series.csv").open(encoding="ascii") as data:
            for line in data:
                event, station, hz, values = line.rstrip().split(",", 3)
                rate = Decimal(hz)
                length = values.count(",") + 1
                if not event or "|" in event or not station or station in events[event]:
                    raise ValueError(f"missing or duplicate source ID {event}/{station}")
                if not rate.is_finite() or rate <= 0 or length < max(BUDGETS):
                    raise ValueError(f"invalid source recording {event}/{station}")
                events[event][station] = rate, length
        sources[split] = events
    us, nz = sources["us"], sources["nz"]
    if len(us) < 2 or not nz or us.keys() & nz.keys():
        raise ValueError("expected disjoint US and NZ events and at least two US events")
    return sources


def average(rows):
    return tuple(map(mean, zip(*rows)))


def validate(reader, sources):
    if reader.fieldnames != HEADER:
        raise ValueError(f"expected CSV header {','.join(HEADER)}")
    pending = {
        (split, event, station, direction, budget, method)
        for split, events in sources.items()
        for event, stations in events.items()
        for station, direction, budget, method in product(stations, DIRECTIONS, BUDGETS, METHODS)
    }
    groups = defaultdict(list)
    schedules = {}
    seeds = None
    for row in reader:
        if None in row or None in row.values():
            raise ValueError("incorrect number of columns")
        split, event, station = row["split"], row["event"], row["station"]
        direction, budget, method = row["direction"], int(row["budget"]), row["method"]
        key = split, event, station, direction, budget, method
        if key not in pending:
            raise ValueError(f"unexpected or duplicate result {key}")
        pending.remove(key)
        # NZ events never appear in the US set, so all US events train each NZ test.
        train = sources["us"].keys() - {event}
        ids = row["train_events"].split("|")
        if set(ids) != train or len(ids) != len(train):
            raise ValueError(f"wrong training events for {key}")
        # In particular there must be just one frozen policy per direction
        # and budget for all external events, including every station.
        model = frozenset(train), direction, budget, method
        schedule = row["schedule"]
        if not schedule or schedules.setdefault(model, schedule) != schedule:
            raise ValueError(f"inconsistent fitted schedule for {key}")
        if (Decimal(row["hz"]), int(row["len"])) != sources[split][event][station]:
            raise ValueError(f"wrong sample rate or length for {key}")
        if seeds is None:
            seeds = int(row["seeds"])
        if seeds <= 0 or int(row["seeds"]) != seeds or int(row["calls"]) != budget:
            raise ValueError(f"invalid seed or call count for {key}")
        scores = [Decimal(row[k]) for k in ("mean_gap", "gap_pct", "exact_pct", "tail_pct")]
        raw, gap, exact, tail = scores
        if not all(s.is_finite() for s in scores) or not (
            raw >= 0 and 0 <= gap <= 100 and 0 <= exact <= tail <= 100
        ):
            raise ValueError(f"invalid gap or hit rate for {key}")
        # Keep percentages only. Native acceleration gaps stay in the station log.
        groups[split, event, direction, budget, method].append((gap, exact, tail))
    if pending:
        raise ValueError(f"missing {len(pending)} results, including {min(pending)}")

    # Average stations first, then budgets within each event before pairing.
    means = {key: average(rows) for key, rows in groups.items()}
    for split, events in sources.items():
        for event, direction, method in product(events, DIRECTIONS, METHODS):
            means[split, event, direction, "all", method] = average(
                means[split, event, direction, b, method] for b in BUDGETS
            )
    return means


def summarize(sources, means, by_event):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    header = ["split", "event"] if by_event else ["split"]
    writer.writerow(header + (
        "direction budget method n_events n_records gap_pct exact_pct tail_pct "
        "delta_vs_refined_pp wins ties losses"
    ).split())
    for split, events in sources.items():
        subsets = [[e] for e in events] if by_event else [list(events)]
        for subset in subsets:
            label = [split, subset[0]] if by_event else [split]
            records = sum(len(events[e]) for e in subset)
            for direction, budget, method in product(DIRECTIONS, (*BUDGETS, "all"), METHODS):
                rows = [means[split, e, direction, budget, method] for e in subset]
                deltas = [
                    row[0] - means[split, e, direction, budget, "refined"][0]
                    for e, row in zip(subset, rows)
                ]
                wins = sum(d < -EPSILON for d in deltas)
                losses = sum(d > EPSILON for d in deltas)
                scores = [*average(rows), mean(deltas)]
                writer.writerow([
                    *label, direction, budget, method, len(subset), records,
                    *(f"{s:.9f}" for s in scores), wins, len(subset) - wins - losses, losses,
                ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--events", action="store_true", help="show one event at a time")
    args = parser.parse_args()
    reader = csv.DictReader(sys.stdin, strict=True)
    try:
        data = recordings()
        summarize(data, validate(reader, data), args.events)
    except (csv.Error, ValueError, InvalidOperation, OSError) as error:
        sys.exit(f"earthquake CSV line {reader.line_num}: {error}")
