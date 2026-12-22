"""Audit fourteen fixed misses, including four previous misses at 4096 calls."""

import argparse
from itertools import accumulate
from pathlib import Path
from statistics import median

import continuation
import plateau
import rebound
import rescue
import turns
from compare import median_interval, short_timing, validation_runs
from summarize import check_trial, remaining
from wide import HERE, check_prefix, controls, missed, paired, path, results

ROOT = HERE / "sweep"
FRESH = range(2201, 2251)
EXTRA = range(2251, 2301)
SMALL = (1916, 2000, 2068)
LARGE = (1901, 1907, 1930, 1942, 1943, 1969, 2080, 2096, 2111, 2126, 2187)
MISSES = {(320, 16, i) for i in SMALL} | {(640, 16, i) for i in LARGE}


def extensions(root, runs):
    """Recheck the previous long runs and keep their calls out of the main totals."""
    extended = []
    for d, ids in [(320, SMALL), (640, (2126,))]:
        def load(file):
            return paired(file, 1, dimensions=(d,), functions=(16,), instances=ids,
                          scaled=False, budget=4096)

        previous = load(path(rescue.ROOT, f"pending{d}"))[1]
        longer = load(path(root, f"extension{d}"))
        extended.append(longer)
        for key in sorted(previous):
            if previous[key]["n50"] or results(previous[key]) != results(longer[0][key]):
                raise ValueError(f"different extended baseline on {key}")
            for short, long in zip(runs, longer):
                check_prefix(short[key], long[key])
            print("Extended to 4096", key, "new hit", longer[1][key]["n50"] or "-",
                  "gap closed", *(round(100 * (1 - remaining(r[key])), 3) for r in longer),
                  "better", longer[1][key]["better_prefixes"])
    return continuation.combine(extended)


def study(root):
    prior = [("weier-a", range(1, 951)), ("weier-b", range(951, 1901)),
             ("review", rescue.REVIEW), ("fresh", rescue.FRESH), ("extra", rescue.EXTRA)]
    runs, losses = continuation.compare_study(root, rescue.ROOT, prior, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected original misses {losses}")
    longer = extensions(root, runs)
    before, after = runs
    for key in sorted(missed(before, False) | {k for k, row in after.items()
                                               if int(row["better_prefixes"])}):
        print("Known" if key[2] < FRESH.start else "Held out", key,
              "old and new first hit", before[key]["n50"] or "-", after[key]["n50"] or "-",
              "gap closed at fixed cap", *(round(100 * (1 - float(r[key]["gap1024"])), 3)
                                            for r in runs))
    return runs, losses, longer


def pilots(root, runs):
    """Rejected variants can have worse best values. Audit their baselines separately."""
    linear = paired(path(root, "linear-control"), 1, dimensions=(640,), functions=(5,),
                    instances=(5, 12))
    for name, d, f, ids in [
        ("pilot320", 320, 16, (225, 846, 913, 1018, 1049, 1332, 1424, 1502, 1506, 1734,
                              1858, 1913, 1916, 1939, 1976, 2000, 2068, 2176)),
        ("pilot640", 640, 16, (843, 1930, 2111, 2126)),
        ("linear", 640, 5, (5, 12)),
    ]:
        before, trial = validation_runs(path(root, name), dimensions=(d,), functions=(f,),
                                        instances=ids)
        reference = linear if f == 5 else runs
        for key, row in sorted(trial.items()):
            check_trial(row)
            if results(before[key]) != results(reference[0][key]):
                raise ValueError(f"different pilot baseline on {key}")
            print(name, key[2], "previous / pilot / final first hits",
                  before[key]["n50"], row["n50"], reference[1][key]["n50"],
                  "worse", row["worse_prefixes"])


def inspect(key, values, points, winner):
    """Reconstruct the changed batch using costs available before the switch."""
    d, _, i = key
    costs = [round(v * 2**48) for v in values]
    initial = min(costs[:3])
    spread = max(costs[:3]) - initial
    peak = max(abs(x - initial) for x in costs[3:11])
    joint = initial - min(costs[11:13])
    best = [costs[0], *accumulate(costs, min)]
    drops = [a - b for a, b in zip(best, best[1:])]
    half = (points[0] + winner) // 2
    if d == 320 and len(values) == 192:
        early = initial - best[128]
        wins = sum(x > 0 for x in drops[128:])
        first = max(costs[13:64]) - min(costs[13:64])
        third = max(costs[13:]) - min(costs[13:])
        if not (d * peak > 8 * spread and 0 < joint <= peak and 2 * peak < early < spread
                and wins <= 2 and first <= 4 * peak < third):
            raise ValueError(f"unexpected third-window switch on {key}")
        print(i, "spread, joint gain, first range, third range and early gain / peak",
              [round(n / peak, 3) for n in (spread, joint, first, third, early)],
              "recent records", wins)
        return half, 0.035
    if d == 640 and len(values) == 72:
        if not (8 * peak < joint <= spread // 2 < initial - best[64]
                and max(costs[13:64]) > initial + peak):
            raise ValueError(f"unexpected extended fit on {key}")
        print(i, "joint, half spread, gain at 64 and 72 / peak",
              [round(n / peak, 3) for n in (joint, spread / 2, initial - best[64],
                                             initial - best[72])])
        return half, 0.035
    if d == 640 and len(values) == 132:
        if not (costs[127] == min(costs) < min(costs[:127]) and
                costs[131] < min(costs[80:96]) < costs[113] < costs[96] < min(costs[:64])
                < min(costs[64:80]) < costs[0] and costs[96] < min(costs[97:113])):
            raise ValueError(f"unexpected preview restart on {key}")
        return winner, 0.04 / (1 + 4 * 68 / d)
    if d == 640 and len(values) == 384:
        gains = [sum(drops[k:k+64]) for k in range(0, 384, 64)]
        wins = [sum(x > 0 for x in drops[k:k+64]) for k in range(0, 384, 64)]
        middle, recent = sum(gains[2:4]), sum(gains[4:])
        stopped = min(gains[3:5]) > peak and wins[5] == 0
        slowed = (middle > max(2 * peak, recent) and wins[3] >= 4
                  and gains[3] > 2 * peak and recent > peak // 2 and gains[5] < peak)
        small = min(wins[2], wins[5]) >= 2 and middle < 2 * peak and recent < peak
        if not (stopped or slowed or small):
            raise ValueError(f"unexpected delayed switch on {key}")
        print(i, "records", wins, "gains / peak", [round(g / peak, 3) for g in gains])
        return (half + winner) // 2, 0.04 if slowed and wins[5] == 1 else 0.035
    raise ValueError(f"unexpected first change on {key}")


def audit(root, replay=None):
    controls(root, rescue.ROOT)
    runs, losses, longer = study(root)
    pilots(root, runs)
    turns.stopping(root, runs, losses)
    stalls = set(longer[0])
    ratios = [int(row["current_us"]) / int(row["previous_us"])
              for name in ("target", "target-repeat")
              for row in rebound.timings(path(root, name))
              if (int(row["d"]), 16, int(row["instance"])) in stalls]
    print("Four long misses", sum(v < 1 for v in ratios), "of", len(ratios),
          "faster, median paired ratio", round(median(ratios), 4))
    # This case had the only median above one. Keep the follow-up separate
    # from the original sample so it doesn't give this instance more weight.
    key = (640, 16, 1969)
    follow = plateau.stopping(root, runs, {key}, name="target-check", repeats=64)[key]
    ratios = [b / a for _, a, b in follow.values()]
    print("1969 follow-up paired median and 95% interval",
          *(round(v, 4) for v in (median(ratios), *median_interval(ratios))))
    print("All Weierstrass cases, time to first hit or scaled cap")
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=24, fresh=FRESH, extra=EXTRA)
    serial = path(root, "short-serial")
    both = paired(serial, 12, functions=(16,), instances=range(FRESH.start, EXTRA.stop),
                  scaled=False, budget=128)
    for short, long in zip(both, runs):
        for key, row in short.items():
            check_prefix(row, long[key])
    short_timing([serial], intervals=True)
    rebound.orders(root, serial=True)
    if replay:
        # Replay the four stalls through 4096 and every other changed
        # trajectory through the scaled cap, even past the first hit.
        full = tuple(short | long for short, long in zip(runs, longer))
        changed = {k for k, row in full[1].items() if int(row["better_prefixes"])}
        continuation.diagnose(replay, full, changed, inspect=inspect)
    return runs, losses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
