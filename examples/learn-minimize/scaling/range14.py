"""Audit progress on the wide joint-probe studies."""

import argparse
import contextlib
import csv
import gzip
import io
import re
from pathlib import Path
from statistics import median

import continuation
import plateau
import reconsider
from compare import median_interval, overhead, short_timing, validation_runs
from wide import HERE, check_prefix, describe, paired, path, results

ROOT = HERE / "range14"
PRIOR = HERE / "reconsider"
IDS = (2723, 2761, 20088, 20144, 20147, 20167, 20177, 20187,
       20220, 20239, 20248, 20256, 20266, 20287)
MISSES = {(640, 16, i) for i in IDS}


def cases():
    with contextlib.redirect_stdout(io.StringIO()):
        old = reconsider.study(PRIOR)[1]
    for name, ids in (("fresh", range(2701, 2801)), ("independent", range(20201, 20301))):
        old.update(validation_runs(path(PRIOR, name), functions=(16,), instances=ids)[1])
    if len(old) != 6200 or {k for k, v in old.items() if not 0 < int(v["n50"] or 0) <= 1024} != MISSES:
        raise ValueError("unexpected previous cohort")
    yield from sorted(old.items())


def studies():
    high = (320, 640)
    wide = (640,)
    weier = (16,)
    # Dimensions, functions, instances, repeats, scaled, fixed cap.
    return {
        "replay640": (wide, weier, IDS, 1, False, 1024),
        "scaled640": (wide, weier, IDS, 1, True, 1024),
        "extension640": (wide, weier, sorted((*IDS, 2622, 2631, 20112, 20132)), 1, False, 4096),
        "extension320": ((320,), weier, (20107, 20187), 1, False, 4096),
        "fresh": (high, weier, range(2801, 2901), 1, True, 1024),
        "independent": (high, weier, range(20301, 20401), 1, True, 1024),
        "fixed": ((20, 40, 80, 160, 320, 640), range(1, 25), range(11, 16), 1, False, 1024),
        "scaled": ((20, 40, 80, 160, 320, 640), range(1, 25), range(11, 16), 1, True, 1024),
        "family": (high, (19, 24), range(66, 86), 1, True, 1024),
        "other": (wide, [f for f in range(1, 25) if f != 16], range(2801, 2811), 1, True, 1024),
        "short": (high, weier, range(2801, 2851), 12, False, 128),
        "sphere": (high, (1,), range(2801, 2851), 12, False, 128),
        "live256": (wide, weier, range(2801, 2851), 24, False, 256),
    }


def read(root, name, spec=None):
    ds, fs, ids, repeats, scaled, cap = spec or studies()[name]
    return paired(path(root, name), repeats, dimensions=ds, functions=fs, instances=ids,
                  scaled=scaled, budget=cap)


def study(root, *, reference_cases=cases, misses=MISSES, reader=read):
    """Reuse an old result only on a matching sequence of inputs from both solvers."""
    old, changes = {}, {}
    file = path(root, "paths")
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
        for row, (key, reference) in zip(csv.DictReader(data), reference_cases(), strict=True):
            n = int(row["first_change"])
            if ((int(row["d"]), 16, int(row["instance"])) != key or key in old
                    or row["budget"] != reference["calls"]
                    or not re.fullmatch("[a-f0-9]{64}", row["trace_sha256"])
                    or not 0 <= n <= int(row["budget"])):
                raise ValueError(f"unexpected path on {key}")
            if n:
                changes[key] = n
            old[key] = dict(reference, better_prefixes="0", worse_prefixes="0")
    if changes.keys() != misses:
        raise ValueError("live comparisons must cover all changed paths")
    fixed = reader(root, "replay640")
    scaled = reader(root, "scaled640")
    new = old.copy()
    for key, n in changes.items():
        if results(old[key]) != results(scaled[0][key]):
            raise ValueError(f"changed baseline on {key}")
        for short, long in zip(fixed, scaled):
            check_prefix(short[key], long[key])
        old[key], new[key] = scaled[0][key], scaled[1][key]
        if not 0 < int(new[key]["n50"] or 0) <= 1024:
            raise ValueError(f"unrecovered case {key}")
        if int(new[key]["better_prefixes"]) > int(new[key]["calls"]) - n + 1:
            raise ValueError(f"impossible improvement before first change on {key}")
        print("Recovery", key[2], n, old[key]["n50"], new[key]["n50"],
              *(round(100 * (1 - float(run[key]["gap1024"])), 3) for run in (old, new)))
    describe(f"{len(misses)} fixed", fixed)
    describe(f"{len(misses)} scaled", scaled)
    describe("All earlier", (old, new))
    return (old, new), changes


def extensions(root, earlier, *, reader=read):
    both = continuation.combine([reader(root, f"extension{d}") for d in (320, 640)])
    for short, long in zip(earlier, both):
        for k, row in long.items():
            check_prefix(short[k], row)
    describe("Extended", both)
    return both


def diagnostics(previous, extended, changes):
    """Independently reconstruct the center and signs at the review, even before divergence."""
    import benchmark
    import numpy as np

    def check(key, trial, points, n):
        if n + 1 != changes[key]:
            raise ValueError(f"unexpected divergence on {key}")
        # A new stride changes the fitted point after the first 16 probes.
        # A new period can leave all the first 16 batches unchanged.
        if n in (256, 256 + 16 * 17):
            at = 256
        elif n in (384, 384 + 16):
            at = 384
        else:
            at = n
        values = trial.values[:at]
        winner = points[np.argmin(values)]
        if at not in (256, 384):
            batch, remainder = divmod(n - 64 + 1, 17)
            if batch not in (2, 4, 6, 12, 16) or remainder not in (0, 1):
                raise ValueError("incomplete batch")
            center = points[n - 1]
            if batch == 2:
                if not np.array_equal(center, winner):
                    center = (center + winner) // 2
                    radius = 0.045
                else:
                    radius = 0.035
            else:
                radius = 0.045 if batch == 6 else 0.04
            radius /= 1 + 4 * (17 * batch / key[0])
            print("Batch", key[2], batch, "second fit deferred", remainder == 0)
        else:
            record = np.diff(np.minimum.accumulate(values), prepend=values[0]) < 0
            wins = record.reshape(-1, 64).sum(axis=1)
            if at == 256:
                center, radius = points[0], 0.045 if min(wins) >= 4 else 0.035
            elif wins[5] > wins[4]:
                center, radius = (points[0] + winner) // 2, 0.045
            else:
                center, radius = winner, 0.035
            print("Windows", key[2], wins)
        offset = round(benchmark.MAX * radius)
        center = center.astype(np.int64)
        for side in (np.maximum(center - offset, 0), np.minimum(center + offset, benchmark.MAX)):
            if not np.all((points[at:at+16] == side).sum(axis=0) == 8):
                raise ValueError(f"unbalanced probes at {at} on {key}")

    continuation.replay_changes(previous, extended, changes, check=check)


def timing(root, earlier, misses=MISSES, repeats=16, *, budget=1024):
    name = "target" if budget == 1024 else f"target{budget}"
    rows = plateau.stopping(root, earlier, misses, repeats=repeats, name=name, budget=budget)
    trials = [t for group in rows.values() for t in group.values()]
    ratios = [b / a for _, a, b in trials]
    by_case = [median(b / a for _, a, b in group.values()) for group in rows.values()]
    interval = median_interval(by_case) if len(by_case) >= 6 else ()
    print("Stopped", len(ratios), "pairs", sum(r < 1 for r in ratios), "faster",
          "median ratio", round(median(ratios), 4), "median by case",
          round(median(by_case), 4), *(round(v, 4) for v in interval))
    for first in ("previous", "current"):
        print("First", first, round(median(b / a for v, a, b in trials if v == first), 4))


def unchanged(root, name, spec=None):
    pair = read(root, name, spec)
    if any(int(row["better_prefixes"]) for row in pair[1].values()):
        raise ValueError(f"unexpected change on {name}")
    return pair


def suite(root, reference, specs):
    for name in ("fixed", "scaled", "family", "other"):
        pair = unchanged(root, name, specs[name])
        if name in ("fixed", "scaled"):
            baseline = read(reference, name, specs[name])[1]
            if any(results(row) != results(baseline[k]) for k, row in pair[0].items()):
                raise ValueError(f"baseline mismatch on {name}")
            short_timing([path(root, name)], intervals=True, field="stop50")
        print(name, len(pair[1]), "calls", sum(int(r["calls"]) for r in pair[1].values()),
              "hits", sum(bool(r["n50"]) for r in pair[1].values()))


def controls(root):
    suite(root, PRIOR, studies())
    for name in ("sphere", "short", "short-repeat"):
        unchanged(root, name, studies()[name.removesuffix("-repeat")])
    short_timing([path(root, "sphere")], intervals=True)
    short_timing([path(root, "short"), path(root, "short-repeat")], intervals=True)
    original = studies()["live256"]
    repeat = (*original[:2], range(2701, 2751), *original[3:])
    for prefix in ("", "prior-"):
        files = []
        for name, spec in (("live256", original), ("repeat256", repeat)):
            unchanged(root, prefix + name, spec)
            files.append(path(root, prefix + name))
            short_timing(files[-1:], intervals=True)
        short_timing(files, intervals=True)


def native(root, *, variants=None, focus=(640, 256)):
    common = (("overhead", 5, 3), ("prior-overhead", 5, 3),
              ("vary", 5, 2), ("cold", 5, 2), ("pressure", 10, 2),
              ("overflow", 20, 2), ("retry-overhead", 5, 2))
    if variants is None:
        variants = (("codegen-overhead", 5, 2), ("copy-overhead", 5, 2),
                    ("no-groups-overhead", 5, 2), ("policy-only-overhead", 5, 2))
    for kind, size, repeat in (*common, *variants):
        files = [path(root, f"{kind}-{layout}-{i}") for layout in ("normal", "swap")
                 for i in range(1, repeat + 1)]
        cells = list(overhead(*files, batch_size=size))
        for workload, d, cap, before, after, ratio in cells:
            print(kind, workload, d, cap, round(before, 3), round(after, 3), round(ratio, 4))
        for layout in (files[:repeat], files[repeat:]):
            print(layout[0].name, f"{focus[0]}D {focus[1]}", next(round(c[-1], 4) for c in
                  overhead(*layout, batch_size=size) if c[:3] == ("replay", *focus)))


def audit(root=ROOT, replay=None):
    earlier, changes = study(root)
    extended = extensions(root, earlier)
    new = continuation.combine([read(root, n) for n in ("fresh", "independent")])
    describe("Held out", new)
    combined = continuation.combine([earlier, new])
    describe("Combined", combined)
    for n in (512, 640, 768, 896, 960, 1024, 2048):
        print("640D budget", n, *(sum(k[0] == 640 and 0 < int(v["n50"] or 0) <= n
                                       for k, v in run.items()) for run in combined))
    timing(root, earlier)
    controls(root)
    native(root)
    if replay:
        diagnostics(replay, extended, changes)
    return combined


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
