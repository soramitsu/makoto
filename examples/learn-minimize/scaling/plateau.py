"""Audit the 320D plateau, three late 640D hits and new held-out problems."""

import argparse
import csv
import gzip
import math
from pathlib import Path
from statistics import median

import continuation
import stalls
from compare import short_timing, validation_runs
from summarize import check_trial, remaining
from wide import HERE, check_prefix, controls, missed, paired, path, results

PRIOR = stalls.ROOT
ROOT = HERE / "plateau"
FRESH = range(1301, 1351)
EXTRA = range(1351, 1401)
PLATEAU = (320, 16, 1297)
MISSES = {PLATEAU, (640, 16, 1202), (640, 16, 1203), (640, 16, 1209)}


def extension(root, runs):
    """Keep the 4,096-call trial separate from the scaled success counts."""
    d, f, i = PLATEAU

    def load(folder):
        return paired(path(folder, "extension"), 1, dimensions=(d,), functions=(f,),
                      instances=(i,), scaled=False, budget=4096)

    extended = load(root)
    if results(extended[0][PLATEAU]) != results(load(PRIOR)[1][PLATEAU]):
        raise ValueError("changed baseline on the 4,096-call extension")
    for version, short, long in zip(("previous", "current"), runs, extended):
        row = long[PLATEAU]
        check_prefix(short[PLATEAU], row)
        print("4096-call check", version, PLATEAU, "first hit", row["n50"] or "-",
              "closure", f"{1 - remaining(row):.3%}")
    print("4096-call check improved prefixes", extended[1][PLATEAU]["better_prefixes"])
    return extended


def study(root):
    prior_blocks = [("weier-a", range(1, 601)), ("weier-b", range(601, 1201)),
                    ("fresh", stalls.FRESH), ("extra", stalls.EXTRA)]
    runs, losses = continuation.compare_study(root, PRIOR, prior_blocks, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected original misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) - losses):
        print("Fresh fixed miss", key, "old and new first hit",
              before[key]["n50"] or "-", after[key]["n50"] or "-")
    extension(root, runs)
    return runs, losses


def pilots(root, runs):
    """Allow losses only in the separately compiled, broader alternatives."""
    print("Pilot D / cases / changed / worse cases / worse prefixes / delayed hits / fixed misses")
    for d in (320, 640):
        ids = list(map(int, (ROOT / f"pilot{d}.txt").read_text().split()))
        if len(set(ids)) != len(ids) or not {i for size, _, i in MISSES if size == d} <= set(ids):
            raise ValueError(f"invalid pilot selection for {d}D")
        baseline, trial = validation_runs(path(root, f"pilot{d}"), dimensions=(d,),
                                          functions=(16,), instances=ids)
        for k, row in trial.items():
            check_trial(row)
            if results(baseline[k]) != results(runs[0][k]):
                raise ValueError(f"changed pilot baseline on {k}")
        worse = [int(row["worse_prefixes"]) for row in trial.values()]
        changed = sum(results(row) != results(baseline[k]) for k, row in trial.items())
        delayed = sum(int(row["n50"] or 2049) > int(baseline[k]["n50"] or 2049)
                      for k, row in trial.items())
        print(d, len(ids), changed, sum(v > 0 for v in worse), sum(worse),
              delayed, len(missed(trial, False)))


def stopping(root, runs, misses=MISSES, *, name="target", repeats=16, budget=1024):
    """A negative count identifies an exhausted budget in the direct API check."""
    file = path(root, name)
    pairs = {key: {} for key in misses}
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
        for row in csv.DictReader(data):
            key = int(row["d"]), 16, int(row["instance"])
            n = int(row["repeat"])
            a, b = int(row["previous_us"]), int(row["current_us"])
            old, new = (run[key] for run in runs)
            threshold = (float(old["f0"]) + float(old["fopt"])) / 2
            ceiling = 1024 * 2**48 + math.floor(threshold * 2**48)
            hit = int(new["n50"])
            if (n in pairs[key] or min(a, b) <= 0 or int(row["ceiling"]) != ceiling
                    or int(row["previous_calls"]) != -budget
                    or int(row["current_calls"]) != (hit if hit <= budget else -budget)):
                raise ValueError(f"invalid target trial on {key}")
            pairs[key][n] = row["first"], a, b
    print("Actual return D / instance / median ms previous and current / ratio / faster pairs")
    for key, group in sorted(pairs.items()):
        if (set(group) != set(range(1, repeats + 1))
                or any({group[n][0], group[n+1][0]} != {"previous", "current"}
                       for n in range(1, repeats + 1, 2))):
            raise ValueError(f"missing or unbalanced target trials on {key}")
        _, old, new = zip(*group.values())
        print(key[0], key[2], median(old) / 1000, median(new) / 1000,
              round(median(new) / median(old), 4), sum(b < a for a, b in zip(old, new)))
    return pairs


def inspect(key, values, points, winner):
    """Reconstruct each center and radius from the observations before the switch."""
    import numpy as np

    d, _, instance = key
    if key == PLATEAU:
        first = min(values[:3])
        second, peak = sorted(abs(x - first) for x in values[3:11])[-2:]
        width = np.ptp(values[13:])
        if not (len(values) == 64 and values[0] == first and min(values[3:11]) == first - peak
                and min(values[11:]) > first - peak and max(values[13:]) > first
                and peak > 2 * second > 0 and 4 * second < width <= 4 * peak):
            raise ValueError("expected an isolated axis gain")
        print(instance, "range / peak", width / peak, "range / second", width / second)
        return winner, 0.035

    prior = min(values[:64])
    first = values[64:80]
    wins = sum(v < values[0] for v in first)
    provisional = prior < min(first)
    second = 96 + int(not provisional)
    deferred = len(values) == 131
    third = second + 16 + int(not deferred)
    b, c = min(values[second-16:second]), min(values[third-16:third])
    if not (len(values) in (131, 132) and 0 < wins < 4 and min(first) < b and c < values[third]):
        raise ValueError(f"expected weak early fits on {key}")
    center, scale = points[-1], 0.035
    if deferred:
        if not (provisional and b > values[0] and prior < min(values[64:])):
            raise ValueError(f"unexpected second deferral on {key}")
        scale = 0.045
    else:
        if values[second] <= max(b, values[third]):
            raise ValueError(f"expected a losing second center on {key}")
        if provisional:
            if not (b < c and prior < min(values[64:])):
                raise ValueError(f"unexpected provisional start on {key}")
            center = (center + winner) // 2
        elif not (values[80] < values[second] and values[-1] < min(values[:-1])):
            raise ValueError(f"expected a winning fourth center on {key}")
    print(instance, "first probe wins", wins, "deferred centers", int(provisional) + int(deferred))
    return center, scale / (1 + 4 * (68 / d))


def audit(root):
    controls(root, PRIOR)
    runs, losses = study(root)
    pilots(root, runs)
    stopping(root, runs)
    print("All Weierstrass cases, time to first hit or scaled cap")
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=24, fresh=FRESH, extra=EXTRA)
    return runs, losses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    runs, losses = audit(args.root)
    if args.replay:
        continuation.diagnose(args.replay, runs, losses, inspect=inspect)
