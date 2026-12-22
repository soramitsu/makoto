"""Audit two 640D recoveries, a broader switching rule and new held-out cases."""

import argparse
from pathlib import Path

import continuation
from compare import validation_runs
from summarize import check_trial, remaining
from wide import HERE, check_prefix, controls, paired, path, results

PRIOR = HERE / "continuation"
ROOT = HERE / "stalls"
FRESH = range(1201, 1251)
EXTRA = range(1251, 1301)


def study(root):
    prior_blocks = [("weier-a", range(1, 551)), ("weier-b", range(551, 1101)),
                    ("fresh", continuation.FRESH), ("extra", continuation.EXTRA)]
    runs, losses = continuation.compare_study(root, PRIOR, prior_blocks, FRESH, EXTRA)
    if losses != {(640, 16, 1101), (640, 16, 1129)}:
        raise ValueError(f"unexpected original misses {losses}")
    for key, row in sorted(runs[1].items()):
        if key[2] >= FRESH.start and (not row["n50"] or int(row["n50"]) > 1024):
            print("Fresh fixed miss", key, "old and new first hit",
                  runs[0][key]["n50"] or "-", row["n50"] or "-")
    # A separate extended replay characterizes the only fresh scaled miss.
    key = (320, 16, 1297)
    extension = paired(path(root, "extension"), 1, dimensions=(320,), functions=(16,),
                       instances=(1297,), scaled=False, budget=4096)
    for version, original, extended in zip(("previous", "current"), runs, extension):
        check_prefix(original[key], extended[key])
        row = extended[key]
        closed = 1 - remaining(row)
        print("4096-call check", version, key, "first hit", row["n50"] or "-", "closure", f"{closed:.3%}")
    # The same two cases are controls at 128 calls, before the search
    # trajectories can diverge. Match every repeat to its own pair.
    file = path(root, "short-two")
    short = paired(file, 96, dimensions=(640,), functions=(16,), instances=(1101, 1129),
                   scaled=False, budget=128)
    for prefix, full in zip(short, runs):
        for k, row in prefix.items():
            check_prefix(row, full[k])
    groups = continuation.repeat_groups(file)
    for key in sorted(losses):
        print(key, "128 calls")
        continuation.describe_repeats(groups[key[2], "previous"], groups[key[2], "current"],
                                      "duration_us")
    return runs, losses


def broad(file, runs, losses):
    """Allow regressions only in the separate experiment without the stall checks."""
    groups = {name: list(map(int, (ROOT / f"{name}.txt").read_text().split()))
              for name in ("early", "late")}
    ids = groups["early"] + groups["late"]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate pilot instance")
    before, pilot = validation_runs(file, dimensions=(640,), functions=(16,), instances=ids)
    for k, row in pilot.items():
        check_trial(row)
        if results(before[k]) != results(runs[0][k]):
            raise ValueError(f"unmatched pilot baseline on {k}")
        expected = row if k in losses else before[k]
        if results(expected) != results(runs[1][k]):
            raise ValueError(f"inconsistent stall check on {k}")
    summary = {}
    for label, instances in groups.items():
        keys = [(640, 16, i) for i in instances]
        changed = sum(results(before[k]) != results(pilot[k]) for k in keys)
        worse = [int(pilot[k]["worse_prefixes"]) for k in keys]
        later = sum(int(pilot[k]["n50"] or 2049) > int(before[k]["n50"] or 2049) for k in keys)
        misses = sum(int(pilot[k]["n50"] or 2049) > 1024 for k in keys)
        summary[label] = len(keys), changed, sum(v > 0 for v in worse), sum(worse), later, misses
    return summary


def inspect(key, values, points, winner):
    """Check the trigger and recover the center and radius from the common prefix."""
    import numpy as np

    d, _, instance = key
    initial = min(values[:3])
    peak = max(abs(v - initial) for v in values[3:11])
    if instance == 1101:
        batches = (d + 31) // 32
        if len(values) != 64 + batches * 17:
            raise ValueError("unexpected preview review")
        if not (initial - min(values[11:13]) <= peak
                and sum(v < values[0] for v in values[64:80]) < 4
                and values[113] < values[96] < values[0]):
            raise ValueError("unexpected initial probe responses")
        centers = values[-52::17]
        if not all(a < b for a, b in zip(centers, centers[1:])):
            raise ValueError("expected three consecutive losing centers")
        print(instance, "recent center costs", centers)
        return points[-1], 0.035 / (1 + 4 * (17 * batches / d))
    if instance != 1129 or len(values) != 384:
        raise ValueError(f"unexpected delayed start {key}")
    low = np.minimum.accumulate(values)
    wins = (np.diff(low, prepend=low[0]) < 0).reshape(6, 64).sum(axis=1)
    if not (wins[2] < 4 <= wins[3] and wins[5] == 0
            and low[127] - low[255] > max(2 * peak, low[255] - low[383])):
        raise ValueError("expected late improvements followed by a stall")
    print(instance, "records per window", wins, "middle and final gains",
          low[127] - low[255], low[255] - low[383])
    return ((points[0] + winner) // 2 + winner) // 2, 0.035


def audit(root):
    controls(root, PRIOR)
    runs, losses = study(root)
    continuation.timing(root, runs, losses, repeats=24, fresh=FRESH, extra=EXTRA)
    comparison = broad(path(root, "broad"), runs, losses)
    print("Unguarded cases / changed / worse cases / worse prefixes / delayed hits / fixed misses")
    for name, counts in comparison.items():
        print(name, *counts)
    return runs, losses, comparison


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    runs, losses, _ = audit(args.root)
    if args.replay:
        continuation.diagnose(args.replay, runs, losses, inspect=inspect)
