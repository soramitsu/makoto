"""Screen independent 640D Weierstrass instances for the 128-call corner review."""

import argparse
import csv
import gzip
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

INSTANCES = range(10001, 20001)
FIELDS = ("instance", "midpoint", "initial", "spread", "probe", "peak", "joint",
          "early_min", "early_max", "recent_min", "recent_max")


def signal(d, midpoint, initial, spread, probe, peak, joint,
           early_min, early_max, recent_min, recent_max):
    # Screen costs alone. A prior switch, or an ineligible search strategy,
    # can still prevent a proposal change on the full paired replay.
    return (d > 512 and d * peak > 8 * spread and initial < midpoint
            and probe < min(initial, joint) and early_min >= probe
            and early_max > midpoint and recent_min < probe
            and max(early_max, recent_max) - min(early_min, recent_min) > 4 * peak)


def summary(values):
    if len(values) != 128:
        raise ValueError("expected 128 objective evaluations")
    costs = [round(v * 2**48) for v in values]
    initial = min(costs[:3])
    probes = costs[3:11]
    early, recent = costs[13:64], costs[64:]
    return (costs[0], initial, max(costs[:3]) - initial, min(probes),
            max(abs(v - initial) for v in probes), min(costs[11:13]),
            min(early), max(early), min(recent), max(recent))


def selected(path):
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as source:
        rows = csv.reader(source)
        if tuple(next(rows)) != FIELDS:
            raise ValueError("unexpected screen fields")
        ids = []
        for expected, row in zip(INSTANCES, rows, strict=True):
            instance, *stats = map(int, row)
            if instance != expected:
                raise ValueError(f"missing screen case {expected}")
            if signal(640, *stats):
                ids.append(instance)
    return ids


def block(args):
    import benchmark
    import paired

    library, instances = args
    paired.initialize({"previous": library}, instances, dimensions=(640,), functions=(16,))
    rows = []
    for i in instances:
        values = []
        benchmark.run_case(640, 16, i, budget=128, trace=values)
        rows.append((i, *summary(values)))
    return rows


def main():
    import paired

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        library = paired.build(Path(tmp), "previous", args.previous)
        batches = [(library, INSTANCES[j:j+250]) for j in range(0, len(INSTANCES), 250)]
        with ProcessPoolExecutor(args.workers) as pool, args.out.open("x", newline="") as dest:
            writer = csv.writer(dest)
            writer.writerow(FIELDS)
            for rows in pool.map(block, batches):
                writer.writerows(rows)
                dest.flush()
                print("Screened through", rows[-1][0], flush=True)
    print("Candidates", *selected(args.out))


if __name__ == "__main__":
    main()
