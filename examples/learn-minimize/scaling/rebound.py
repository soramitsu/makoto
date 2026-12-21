"""Compare four late 640D hits, the previous 3,600 cases and a new holdout."""

import argparse
import csv
import gzip
from collections import defaultdict
from itertools import accumulate
from pathlib import Path
from statistics import median

import continuation
import recall
import turns
from compare import median_interval, overhead, short_timing, validation_runs
from summarize import check_trial
from wide import HERE, check_prefix, controls, missed, paired, path, results

ROOT = HERE / "rebound"
FRESH = range(1801, 1851)
EXTRA = range(1851, 1901)
MISSES = {(640, 16, i) for i in (1707, 1708, 1781, 1792)}
PILOT = (87, 230, 242, 943, 975, 1154, 1707, 1708, 1781, 1792)


def study(root):
    prior = [("weier-a", range(1, 851)), ("weier-b", range(851, 1701)),
             ("fresh", recall.FRESH), ("extra", recall.EXTRA)]
    runs, losses = continuation.compare_study(root, recall.ROOT, prior, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected original misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) - losses):
        print("Held out fixed miss", key, "old and new first hit",
              before[key]["n50"] or "-", after[key]["n50"] or "-",
              "gap closed at cap", round(100 * (1 - float(after[key]["gap1024"])), 3))
    # Missing hit counts are failures, including when both budgets coincide.
    pending = missed(before, True)
    if pending:
        longer = paired(path(root, "extended"), 1, dimensions=(320,), functions=(16,),
                        instances=sorted(k[2] for k in pending), scaled=False, budget=4096)
        if longer[0].keys() != pending:
            raise ValueError("extended cases differ from scaled misses")
        for key in sorted(pending):
            for short, long in zip(runs, longer):
                check_prefix(short[key], long[key])
            print("Extended to 4096", key, "previous and current first hit",
                  *(run[key]["n50"] or "miss" for run in longer))
    return runs, losses


def pilot(root, runs):
    """Try retaining three quarters of the displacement without confirming a rebound."""
    before, trial = validation_runs(path(root, "pilot"), dimensions=(640,), functions=(16,),
                                    instances=PILOT)
    for key, row in sorted(trial.items()):
        check_trial(row)
        if results(before[key]) != results(runs[0][key]):
            raise ValueError(f"different pilot baseline on {key}")
        print("Pilot", key[2], "previous / broad / final first hits",
              before[key]["n50"], row["n50"], runs[1][key]["n50"],
              "worse", row["worse_prefixes"])


def inspect(key, values, points, winner):
    """Reconstruct the first changed batch without the function's target."""
    d, _, i = key
    costs = [round(x * 2**48) for x in values]
    best = [costs[0], *accumulate(costs[:384], min)]
    drops = [a - b for a, b in zip(best, best[1:])]
    gains = [sum(drops[k:k+64]) for k in range(0, 384, 64)]
    wins = [sum(x > 0 for x in drops[k:k+64]) for k in range(0, 384, 64)]
    peak = max(abs(x - min(costs[:3])) for x in costs[3:11])
    quarter = (d + 63) // 64
    if len(values) == 384:
        center = ((points[0] + winner) // 2 + winner) // 2
        if (wins[2] >= 4 and sum(gains[2:4]) > max(2 * peak, sum(gains[4:]))
                and wins[4:] == [1, 1] and gains[5] > gains[4]):
            scale = 0.045
        elif (wins[2] == 0 and wins[3] >= 4 and wins[4] < 4 and wins[5] >= 4
              and not (wins[1] < 4 and gains[4] >= 2 * peak)):
            scale = 0.035
        else:
            raise ValueError(f"unexpected record counts on {key}")
    elif len(values) == 384 + 17 * quarter:
        if (wins[2] or costs[-1] >= min(costs[:-1]) or costs[-18] >= min(costs[:-18])):
            raise ValueError(f"expected two winning centers on {key}")
        center, scale = points[-1], 0.035 / (1 + 4 * 17 * quarter / d)
    else:
        raise ValueError(f"unexpected first change on {key}")
    print(i, "window records", wins, "radius", scale)
    return center, scale


def timings(file):
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt", newline="") as source:
        yield from csv.DictReader(source)


def report_order(label, ratios):
    print(label, "pairs", sum(len(group) for group in ratios.values()),
          "previous first / current first",
          *(round(median(ratios[v]), 4) for v in ("previous", "current")))


def orders(root, *, serial=False):
    """Check both orders and count each problem once in the sign interval."""
    groups = [(name, ("", "-repeat", "-extra"), 24) for name in ("short", "sphere")]
    if serial:
        groups.append(("short-serial", ("",), 12))
    for label, suffixes, repeats in groups:
        cases = defaultdict(list)
        order = defaultdict(lambda: defaultdict(list))
        for suffix in suffixes:
            file = path(root, label + suffix)
            rows = timings(file)
            first = {}
            for row in rows:
                key = int(row["d"]), int(row["instance"]), int(row["repeat"])
                if key not in first:
                    first[key] = row
                    continue
                lead = first.pop(key)
                times = {r["version"]: int(r["duration_us"]) for r in (lead, row)}
                ratio = times["current"] / times["previous"]
                cases[key[:2]].append(ratio)
                order[key[0]][lead["version"]].append(ratio)
            if first:
                raise ValueError(f"incomplete pair in {file}")
        for d in (320, 640):
            report_order((label, d), order[d])
            group = [p for (dim, _), p in cases.items() if dim == d]
            if (len(group) != 100 or any(len(pair) != repeats for pair in group)
                    or any(len(order[d][v]) != 50 * repeats for v in ("previous", "current"))):
                raise ValueError(f"unbalanced pairs for {label} at {d}")
            ratios = list(map(median, group))
            print("Median of case paired ratios, 95% interval",
                  *(round(x, 4) for x in (median(ratios), *median_interval(ratios))))
    actual = defaultdict(list)
    for label in ("target", "target-repeat"):
        for row in timings(path(root, label)):
            actual[row["first"]].append(int(row["current_us"]) / int(row["previous_us"]))
    report_order("Target", actual)
    for label, suffixes in [("overhead", ("", "-repeat", "-3", "-4", "-5", "-6")),
                            ("vary", ("", "-repeat", "-3"))]:
        files = [path(root, label + suffix) for suffix in suffixes]
        order = defaultdict(lambda: defaultdict(list))
        for file in files:
            for row in timings(file):
                key = row["workload"], int(row["d"]), int(row["budget"])
                first = "previous" if int(row["repeat"]) % 2 else "current"
                order[key][first].append(int(row["current_ns"]) / int(row["previous_ns"]))
        for row in overhead(*files, batch_size=5):
            report_order((label, *row[:3], round(row[-1], 4)), order[row[:3]])


def audit(root):
    controls(root, recall.ROOT)
    runs, losses = study(root)
    pilot(root, runs)
    turns.stopping(root, runs, losses)
    print("All Weierstrass cases, time to first hit or scaled cap")
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=24, fresh=FRESH, extra=EXTRA)
    orders(root)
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
