"""Audit the eight 640D Weierstrass misses and 200 new held-out cases."""

import argparse
from pathlib import Path

import continuation
import turns
from compare import short_timing, validation_runs
from summarize import check_trial
from wide import HERE, controls, missed, path, results

PRIOR = turns.ROOT
ROOT = HERE / "recall"
FRESH = range(1701, 1751)
EXTRA = range(1751, 1801)
MISSES = {(640, 16, i) for i in (1425, 1505, 1631, 1633, 1669, 1682, 1695, 1696)}


def study(root):
    prior_blocks = [("weier-a", range(1, 701)), ("weier-b", range(701, 1401)),
                    ("review", turns.REVIEW), ("fresh", turns.FRESH), ("extra", turns.EXTRA)]
    runs, losses = continuation.compare_study(root, PRIOR, prior_blocks, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected original misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) - losses):
        print("Held out fixed miss", key, "old and new first hit",
              before[key]["n50"] or "-", after[key]["n50"] or "-")
    return runs, losses


def pilot(root, runs):
    """Measure the effect of relaxing the two checks after a provisional start."""
    ids = list(map(int, (ROOT / "pilot.txt").read_text().split()))
    if len(ids) != len(set(ids)) or len(ids) != 21 or not {1505, 1631, 1633, 1695} <= set(ids):
        raise ValueError("invalid provisional-start sample")
    before, trial = validation_runs(path(root, "pilot"), dimensions=(640,), functions=(16,),
                                    instances=ids)
    for key, row in trial.items():
        check_trial(row)
        if results(before[key]) != results(runs[0][key]):
            raise ValueError(f"different pilot baseline on {key}")
        if key in MISSES and results(row) != results(runs[1][key]):
            raise ValueError(f"unexpected pilot results on {key}")
    worse = [int(row["worse_prefixes"]) for row in trial.values()]
    delayed = sum(int(row["n50"] or 2049) > int(before[k]["n50"] or 2049)
                  for k, row in trial.items())
    print("Relaxed checks, cases / worse cases / worse prefixes / delayed hits",
          len(ids), sum(n > 0 for n in worse), sum(worse), delayed)


def inspect(key, values, points, winner):
    """Infer the next balanced batch from the common history, without using the optimum."""
    from itertools import accumulate

    d, _, i = key
    n = len(values)
    costs = [round(v * 2**48) for v in values]
    midpoint = costs[0]
    initial = min(costs[:3])
    peak = max(abs(x - initial) for x in costs[3:11])

    def wins(batch):
        return sum(x < midpoint for x in batch)

    if n == 64 + 17 * ((d + 31) // 32 + 4):
        first, second, third = costs[64:80], costs[80:96], costs[97:113]
        prior = min(costs[:64])
        u, v = costs[96], costs[113]
        if not (prior < min(first) < midpoint and wins(first) < 8
                and initial - min(costs[11:13]) > peak and max(u, v) < midpoint
                and wins(third) >= wins(second) and costs[-1] < min(costs[:-1])):
            raise ValueError(f"unexpected provisional start on {key}")
        if wins(first) == 1 and v < min(prior, u, min(second), min(third)):
            scale = 0.03
        elif min(third) > min(second) and 2 * u > midpoint + min(second) and v > min(first):
            scale = 0.04
        else:
            raise ValueError(f"unexpected third fit on {key}")
        center, batches = points[-1], (n - 64) // 17
    elif n in (384, 452, 486):
        best = [midpoint, *accumulate(costs[:384], min)]
        drops = [a - b for a, b in zip(best, best[1:])]
        gains = [sum(drops[k:k+64]) for k in range(0, 384, 64)]
        records = [sum(x > 0 for x in drops[k:k+64]) for k in range(0, 384, 64)]
        batches = (n - 384) // 17
        probes = [costs[k:k+16] for k in range(384, n, 17)]
        fits = costs[400:n:17]
        if batches and best[-1] >= min(costs[384:]):
            raise ValueError(f"earlier winner already overtaken on {key}")
        if not batches:
            if not (gains[2] > gains[3] and sum(gains[2:4]) > max(2 * peak, sum(gains[4:]))
                    and records[4:] == [1, 1]):
                raise ValueError(f"missing isolated records on {key}")
            center, scale = ((points[0] + winner) // 2 + winner) // 2, 0.04
        elif batches == 4:
            a, b, c, e = map(min, probes)
            if not (8 <= wins(probes[0]) < wins(probes[1]) < wins(probes[2])
                    and a > b > c and (e > c or fits[-1] > fits[-2])):
                raise ValueError(f"unexpected delayed reversal on {key}")
            center, scale = (points[-1] if fits[-1] < e else winner), 0.04
        else:
            if not (gains[3] < gains[2] and records[4] >= 2 and records[4] > records[5]
                    and all(a > b for a, b in zip(fits, fits[1:]))
                    and min(probes[-2]) < fits[-2]
                    and min(probes[-1]) > max(fits[-1], min(probes[-2]))):
                raise ValueError(f"unexpected sixth fit on {key}")
            center, scale = points[-1], 0.035
    else:
        raise ValueError(f"unexpected first change after {n} calls on {key}")
    print(i, "completed batches", batches, "radius scale", scale)
    return center, scale / (1 + 4 * (17 * batches / d))


def audit(root):
    controls(root, PRIOR)
    runs, losses = study(root)
    pilot(root, runs)
    turns.stopping(root, runs, losses)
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
        changed = {k for k, row in runs[1].items() if int(row["better_prefixes"])}
        continuation.diagnose(args.replay, runs, changed, inspect=inspect)
