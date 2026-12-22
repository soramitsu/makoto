"""Check the 640D recovery study against archived or freshly generated trials."""

import argparse
import csv
import gzip
from collections import defaultdict
from pathlib import Path
from statistics import mean, median

from compare import (elapsed, holdout_runs, overhead, paired_times, short_timing,
                     validation_runs, weierstrass_runs)
from summarize import ARCHIVE, TARGETS, check_trial, read_trials, summarize


HERE = ARCHIVE.parent
MISSES = (440, 446, 468, 472, 476, 1038, 1040)
FRESH = range(1051, 1101)


def path(root, name):
    raw = root / f"{name}.csv"
    return raw if raw.exists() else root / f"{name}.csv.gz"


def results(row):
    return {k: v for k, v in row.items() if not k.startswith("us")
            and k not in ("duration_us", "better_prefixes", "worse_prefixes")}


def controls(root, previous=None):
    """Compare both dimensions, every solver and every non-time field."""
    for name, prior in (("fixed", "trials"), ("scaled", "scaled"), ("serial", "serial")):
        def load(file):
            return read_trials(file, full=name != "serial", scaled=name == "scaled")

        old = load(path(previous, name) if previous is not None else HERE / f"{prior}.csv.gz")
        new = load(path(root, name))
        if old.keys() != new.keys() or any(results(old[k]) != results(new[k]) for k in old):
            raise ValueError(f"changed {name} suite")
        print(name, len(new), "trials match all non-time fields")
        for solver in sorted({k[-1] for k in new}):
            rows = [v for k, v in new.items() if k[-1] == solver]
            print(solver, "hits", *(sum(bool(r[f"n{t}"]) for r in rows) for t in TARGETS),
                  "mean calls", round(mean(int(r["n50"] or r["budget"]) for r in rows), 3))
        if name == "serial":
            continue
        metrics = list(summarize(new, range(1, 25)))
        for d in sorted({k[0] for k in new}):
            scores = {r["solver"]: r["half_ms"] for r in metrics if r["d"] == d and r["target"] == 50}
            print(d, "half ms", scores["Makoto"], "next",
                  min(((v, s) for s, v in scores.items() if s != "Makoto" and v), default=None))
        if name == "fixed":
            reference = {k[:3]: v for k, v in old.items() if k[-1] == "Makoto"}
            for field, group, n, ratio, wins, before, after in paired_times(
                    path(root, "main"), reference, reference, repeats=4):
                if field in ("duration_us", "stop50") and group in ("all", "multi320+", "f16_320+"):
                    print(field, group, n, round(ratio, 4), wins, round(before, 3), round(after, 3))


def paired(file, repeats, **kwargs):
    pair = validation_runs(file, **kwargs)
    # Check all repeats, including matching costs, budgets and per-call comparisons.
    list(paired_times(file, *pair, repeats=repeats))
    for key, a in pair[0].items():
        b = pair[1][key]
        if int(a["calls"]) != int(a["budget"]) or a["calls"] != b["calls"]:
            raise ValueError(f"unexpected early stop on {key}")
        if not int(b["better_prefixes"]) and results(a) != results(b):
            raise ValueError(f"different results despite identical incumbents on {key}")
        for field in ("best", *(k for k in a if k.startswith("gap") and a[k])):
            if float(b[field]) > float(a[field]):
                raise ValueError(f"worse {field} on {key}")
        for t in TARGETS:
            if a[f"n{t}"] and (not b[f"n{t}"] or int(a[f"n{t}"]) < int(b[f"n{t}"])):
                raise ValueError(f"lost or delayed {t}% hit on {key}")
    return pair


def history():
    sources = (weierstrass_runs(HERE / "weierstrass.csv.gz"),
               validation_runs(HERE / "validation.csv.gz"),
               holdout_runs(HERE / "holdout.csv.gz"),
               validation_runs(HERE / "audit.csv.gz", functions=(16,), instances=range(136, 486)),
               holdout_runs(HERE / "fresh.csv.gz", fresh=True))
    return {key: row for _, current in sources for key, row in current.items()}


def missed(run, scaled):
    return {k for k, row in run.items() if not row["n50"] or
            (not scaled and int(row["n50"]) > 1024)}


def describe(title, runs):
    previous, current = runs
    print(title, len(previous), "calls / better / worse",
          *(sum(int(row[field]) for row in current.values())
            for field in ("calls", "better_prefixes", "worse_prefixes")))
    for scaled in (False, True):
        def calls(row):
            cap = int(row["budget"]) if scaled else 1024
            return min(int(row["n50"] or cap), cap)

        print("scaled" if scaled else "fixed",
              [(len(r) - len(missed(r, scaled)), round(mean(map(calls, r.values())), 3))
               for r in runs], "remaining", sorted(missed(current, scaled)))


def study(root):
    parts = []
    for name, ids, repeats in [("weier-a", range(1, 526), 1), ("weier-b", range(526, 1051), 1),
                               ("fresh", FRESH, 2)]:
        parts.append(paired(path(root, name), repeats, functions=(16,), instances=ids))
    all_runs = tuple({k: r for part in parts for k, r in part[index].items()} for index in (0, 1))
    family = paired(path(root, "family"), 1, functions=(19, 24))
    archived = history()
    for key, row in archived.items():
        previous = (all_runs if key[1] == 16 else family)[0][key]
        if results(previous) != results(row):
            raise ValueError(f"baseline mismatch on {key}")
    original = tuple({k: r for k, r in run.items() if k in archived} for run in all_runs)
    if missed(original[0], False) != {(640, 16, i) for i in MISSES}:
        raise ValueError("unexpected original losses")
    describe("Original", original)
    describe("Additional", [{k: r for k, r in run.items() if 486 <= k[2] <= 1000} for run in all_runs])
    describe("Fresh", parts[-1])
    describe("All", all_runs)
    describe("Other two families", family)
    print("Changed cases, first hits and fixed closure")
    for k, a in sorted(all_runs[0].items()):
        b = all_runs[1][k]
        if int(b["better_prefixes"]):
            print(k, a["n50"] or "-", b["n50"] or "-",
                  *(round(100 * (1 - float(r["gap1024"])), 4) for r in (a, b)),
                  b["better_prefixes"])
    return all_runs


def timing(root, runs):
    file = path(root, "replay")
    fixed = paired(file, 16, dimensions=(640,), functions=(16,), instances=MISSES, scaled=False)
    for short, long in zip(fixed, runs):
        for k, row in short.items():
            check_prefix(row, long[k])
    groups = defaultdict(list)
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
        for row in csv.DictReader(data):
            groups[int(row["instance"]), row["version"]].append(elapsed(row, "stop50"))
    ratios = []
    for i in MISSES:
        a, b = (median(groups[i, v]) / 1000 for v in ("previous", "current"))
        ratios.append(b / a)
        print(i, "ms to stop", round(a, 3), round(b, 3), round(b / a, 4))
    print("Median time ratio", round(median(ratios), 4))
    short_runs(root, runs, FRESH)
    for row in overhead(path(root, "overhead"), path(root, "overhead-repeat"), batch_size=5):
        print(*row[:3], *(round(v, 4) for v in row[3:]))


def short_runs(root, runs, instances, extra=None):
    for label, function in (("short", 16), ("sphere", 1)):
        files = [("", instances, 12), ("-repeat", instances, 12)]
        if extra is not None:
            files.append(("-extra", extra, 24))
        paths = []
        for suffix, ids, repeats in files:
            file = path(root, label + suffix)
            pair = paired(file, repeats, functions=(function,), instances=ids, scaled=False, budget=128)
            if function == 16:
                for short, long in zip(pair, runs):
                    for k, row in short.items():
                        check_prefix(row, long[k])
            short_timing([file])
            paths.append(file)
            if len(paths) > 1:
                short_timing(paths, intervals=extra is not None and len(paths) == len(files))


def check_prefix(short, long):
    for field in ("f0", "fopt", "seed", *(k for k in short if k.startswith("gap") and short[k])):
        if short[field] != long[field]:
            raise ValueError(f"prefix mismatch in {field}")
    for t in TARGETS:
        h = long[f"n{t}"]
        if short[f"n{t}"] != (h if h and int(h) <= int(short["budget"]) else ""):
            raise ValueError(f"prefix mismatch at {t}%")
    additional = int(long["calls"]) - int(short["calls"])
    improved = int(long["better_prefixes"]) - int(short["better_prefixes"])
    if not 0 <= improved <= additional:
        raise ValueError("inconsistent number of improved incumbents across budgets")


def unconditional(file, runs):
    """Check the separate experiment that intentionally removed the slowdown test."""
    ids = list(map(int, (HERE / "wide/delayed.txt").read_text().split()))
    before, pilot = validation_runs(file, dimensions=(640,), functions=(16,), instances=ids)
    for k, row in pilot.items():
        check_trial(row)
        if results(before[k]) != results(runs[0][k]):
            raise ValueError(f"unmatched pilot baseline on {k}")
        final = runs[1][k]
        expected = row if int(final["better_prefixes"]) else before[k]
        if results(expected) != results(final):
            raise ValueError(f"inconsistent slowdown check on {k}")
    worse = {k for k, r in pilot.items() if int(r["worse_prefixes"])}
    later = {k for k in pilot if int(pilot[k]["n50"] or 2049) > int(before[k]["n50"] or 2049)}
    return len(worse), len(later), sum(int(r["worse_prefixes"]) for r in pilot.values())


def diagnose(previous, runs):
    """Recover switch points from actual proposals, outside timed trials."""
    import tempfile

    import benchmark
    import numpy as np
    from diagnose import Trace, replay
    from paired import build

    benchmark.SOLVERS = ("Makoto",)
    with tempfile.TemporaryDirectory() as tmp:
        before = {}
        for name, source, data in zip(("previous", "current"),
                                      (previous, benchmark.SOURCE.parent), runs):
            benchmark.initialize(build(Path(tmp), name, source))
            selection = ",".join(map(str, MISSES))
            benchmark.suite = benchmark.cocoex.Suite(
                "bbob-largescale", f"instances:{selection}", "dimensions: 640 function_indices: 16")
            for i in MISSES:
                key = (640, 16, i)
                trial, gap = replay((*key, "Makoto"), data[key], Trace)
                points = np.asarray(trial.points)
                if name == "previous":
                    before[i] = points, gap
                    continue
                x, old = before.pop(i)
                changed = np.flatnonzero((x != points).any(axis=1))
                better = np.flatnonzero(gap < old)
                if (not changed.size or not better.size or np.any(gap > old)
                        or better.size != int(data[key]["better_prefixes"])):
                    raise ValueError(f"unexpected replay on {key}")
                first = int(changed[0])
                if i == 476:
                    center, radius = points[0], 0.045
                elif i in (440, 472):
                    winner = int(np.argmin(trial.values[:first]))
                    center = (points[winner] + points[first - 1]) // 2
                    batches = (first - 64) // 17
                    radius = 0.035 / (1 + 4 * (17 * batches / 640))
                else:
                    winner = int(np.argmin(trial.values[:384]))
                    center = (points[winner] + points[0]) // 2
                    radius = 0.045
                offsets = points[first:first + 16].astype(np.int64) - center.astype(np.int64)
                if (not np.all(np.abs(offsets) == round(benchmark.MAX * radius))
                        or np.any(offsets.sum(axis=0))):
                    raise ValueError(f"unexpected probe displacements on {key}")
                print(i, "first changed proposal", first + 1, "first improvement", better[0] + 1,
                      "better", better.size)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=HERE / "wide")
    parser.add_argument("--replay", type=Path, help="Directory containing the previous solver")
    parser.add_argument("--pilot", type=Path, help="Optional unguarded comparison on 42 delayed starts")
    args = parser.parse_args()
    controls(args.root)
    runs = study(args.root)
    timing(args.root, runs)
    if args.pilot:
        print("Pilot cases worse / later / worse prefixes", *unconditional(args.pilot, runs))
    if args.replay:
        diagnose(args.replay, runs)
