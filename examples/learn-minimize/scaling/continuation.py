"""Check the 24 fixed misses, held-out problems, controls and alternating timings."""

import argparse
import csv
import gzip
from collections import defaultdict
from pathlib import Path
from statistics import median

from compare import elapsed, median_interval, overhead, validation_runs
from wide import (HERE, check_prefix, controls, describe, missed, paired, path,
                  results, short_runs)

PRIOR = HERE / "wide"
FRESH = range(1101, 1151)
EXTRA = range(1151, 1201)


def combine(parts):
    """Join disjoint blocks of matched problems without counting repeats twice."""
    joined = ({}, {})
    for part in parts:
        for dest, source in zip(joined, part, strict=True):
            if dest.keys() & source.keys():
                raise ValueError("duplicate problem block")
            dest.update(source)
    return joined


def study(root):
    prior_blocks = [("weier-a", range(1, 526)), ("weier-b", range(526, 1051)),
                    ("fresh", range(1051, 1101))]
    return compare_study(root, PRIOR, prior_blocks, FRESH, EXTRA)


def compare_study(root, prior, prior_blocks, fresh_ids, extra_ids, *, review_ids=None):
    """Verify the complete previous sample before adding new blocks."""
    def block(name, ids, repeats=1):
        return paired(path(root, name), repeats, functions=(16,), instances=ids)

    stop = review_ids.start if review_ids else fresh_ids.start
    split = (stop - 1) // 2
    known = combine([block("weier-a", range(1, split + 1)),
                     block("weier-b", range(split + 1, stop))])
    family = paired(path(root, "family"), 1, functions=(19, 24))
    historical = combine(validation_runs(path(prior, name), instances=ids, functions=(16,))
                         for name, ids in prior_blocks)
    previous_family = validation_runs(path(prior, "family"), functions=(19, 24))
    for archived, baseline in [(historical[1], known[0]), (previous_family[1], family[0])]:
        if archived.keys() != baseline.keys():
            raise ValueError("incomplete historical coverage")
        for key, row in archived.items():
            if results(baseline[key]) != results(row):
                raise ValueError(f"baseline changed on {key}")
    held_out = combine([block("fresh", fresh_ids, 2), block("extra", extra_ids)])
    review = block("review", review_ids) if review_ids else None
    return report(known, held_out, family, review)


def report(known, held_out, family, review=None):
    for d in (320, 640):
        describe(f"Known {d}D", [{k: r for k, r in run.items() if k[0] == d} for run in known])
    describe("Known", known)
    if review:
        describe("Additional development cases", review)
    describe("Held out", held_out)
    runs = combine([known, review, held_out] if review else [known, held_out])
    describe("Combined", runs)
    for d in (320, 640):
        print(d, "hits by budget across", sum(k[0] == d for k in runs[0]), "instances")
        for cap in (128, 256, 512, 640, 768, 896, 960, 1024):
            print(cap, *(sum(1 for key, r in run.items() if key[0] == d
                             and r["n50"] and int(r["n50"]) <= cap) for run in runs))
    describe("Griewank-Rosenbrock and Lunacek", family)
    losses = missed(known[0], False)
    selected = [{k: r for k, r in run.items() if k in losses} for run in known]
    describe("Original misses", selected)
    return runs, losses


def repeat_groups(file):
    """Index a validated single-dimension, single-function replay by pair."""
    groups = defaultdict(dict)
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
        for row in csv.DictReader(data):
            groups[int(row["instance"]), row["version"]][int(row["repeat"])] = row
    return groups


def describe_repeats(old, new, field):
    pairs = [elapsed(new[n], field) / elapsed(old[n], field) for n in old]
    times = [median(elapsed(r, field) for r in g.values()) for g in (old, new)]
    print(field, "ratio of medians", round(times[1] / times[0], 4),
          "faster", sum(r < 1 for r in pairs), "of", len(pairs),
          "paired median", round(median(pairs), 4),
          "95% interval", *(round(v, 4) for v in median_interval(pairs)))


def timing(root, runs, losses, *, repeats=8, fresh=FRESH, extra=EXTRA):
    ratios = []
    for d in sorted({k[0] for k in losses}):
        ids = sorted(k[2] for k in losses if k[0] == d)
        file = path(root, f"replay{d}")
        fixed = paired(file, repeats, dimensions=(d,), functions=(16,), instances=ids, scaled=False)
        for short, long in zip(fixed, runs):
            for k, row in short.items():
                check_prefix(row, long[k])
        groups = repeat_groups(file)
        print("D instance first hits, % closure at cap, ms to hit or cap, better prefixes")
        for i in ids:
            key = (d, 16, i)
            old, new = (groups[i, v] for v in ("previous", "current"))
            a, b = (median(elapsed(r, "stop50") for r in g.values()) / 1000 for g in (old, new))
            ratios.append(b / a)
            print(d, i, *(r[key]["n50"] or "-" for r in runs),
                  *(round(100 * (1 - float(r[key]["gap1024"])), 3) for r in runs),
                  round(a, 3), round(b, 3), runs[1][key]["better_prefixes"])
            if len(losses) < 6:
                # With too few cases for a case-level interval, report the
                # variation across matched repeats of each problem instead.
                for field in ("stop50", "duration_us"):
                    describe_repeats(old, new, field)
    print("Median time ratio", round(median(ratios), 4), "faster", sum(r < 1 for r in ratios))
    if len(ratios) >= 6:
        print("95% median ratio interval", *(round(v, 4) for v in median_interval(ratios)))
    short_runs(root, runs, fresh, extra)
    files = [path(root, "overhead" + suffix) for suffix in ("", "-repeat", "-3", "-4", "-5", "-6")]
    print("Native medians in microseconds, pooled ratio and range of run ratios")
    individual = [{s[:3]: s[-1] for s in overhead(file, batch_size=5)} for file in files]
    for row in overhead(*files, batch_size=5):
        ratios = [run[row[:3]] for run in individual]
        print(*row[:3], *(round(v, 4) for v in (*row[3:], min(ratios), max(ratios))))


def replay_changes(previous, runs, losses, *, check=None):
    """Recompute differences in the proposals and every incumbent outside timing."""
    import tempfile

    import benchmark
    import numpy as np
    from diagnose import Trace, replay
    import paired as runner

    benchmark.SOLVERS = ("Makoto",)
    with tempfile.TemporaryDirectory() as tmp:
        sources = {"previous": previous, "current": benchmark.SOURCE.parent}
        libs = {v: runner.build(Path(tmp), v, src) for v, src in sources.items()}
        runner.initialize(libs, [k[2] for k in losses], dimensions=(320, 640), functions=(16,))
        for d, f, i in sorted(losses):
            key = d, f, i
            traces = []
            for version, run in zip(sources, runs):
                benchmark.library = runner.libraries[version][1]
                trial, _ = replay((*key, "Makoto"), run[key], Trace)
                traces.append((np.asarray(trial.points), np.minimum.accumulate(trial.values)))
            (old, before), (points, after) = traces
            better = np.flatnonzero(after < before)
            changed = np.flatnonzero((points != old).any(axis=1))
            if (not changed.size or not better.size or np.any(after > before)
                    or better.size != int(runs[1][key]["better_prefixes"])):
                raise ValueError(f"unexpected trajectory on {key}")
            n = int(changed[0])
            if check is not None:
                check(key, trial, points, n)
            print(d, i, "first change", n + 1, "first improvement", better[0] + 1,
                  "better", better.size)


def diagnose(previous, runs, losses, *, inspect=None):
    """Verify the first changed batch of balanced probes for a projection study."""
    import benchmark
    import numpy as np

    def check(key, trial, points, n):
        d = key[0]
        winner = points[np.argmin(trial.values[:n])]

        def balanced(center, radius):
            # Each column uses eight positive and eight negative steps,
            # including when one side clips at a face of the box.
            step = round(benchmark.MAX * radius)
            center = center.astype(np.int64)
            lo = np.maximum(0, center - step)
            hi = np.minimum(benchmark.MAX, center + step)
            batch = points[n:n + 16]
            return all(np.all((batch == side).sum(axis=0) == 8) for side in (lo, hi))

        if inspect is not None:
            center, radius = inspect(key, trial.values[:n], points[:n], winner)
        elif n in (64, 96, 128):
            center, radius = winner, 0.015 if d <= 512 else 0.05
        elif n == 384:
            center, radius = (points[0] + winner) // 2, 0.05
            if not balanced(center, radius):
                center = (center + winner) // 2
        else:
            center = points[n - 1]
            # Provisional starts spent the saved call within the fourth batch.
            if (n - 64) % 17 == 0:
                batches, scale = (n - 64) // 17, 0.035
            else:
                batches, partial = divmod(n - 384, 17)
                if partial or batches < d // 32:
                    raise ValueError(f"unexpected batch boundary on {key}")
                scale = 0.06 if batches > d // 32 and np.array_equal(winner, center) else 0.04
            radius = scale / (1 + 4 * (17 * batches / d))
        if not balanced(center, radius):
            raise ValueError(f"unexpected probe offsets on {key}")

    replay_changes(previous, runs, losses, check=check)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=HERE / "continuation")
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    controls(args.root, PRIOR)
    runs, losses = study(args.root)
    timing(args.root, runs, losses)
    if args.replay:
        diagnose(args.replay, runs, losses)
