"""Audit all eight Weierstrass recoveries and the 640D short timings."""

import argparse
import contextlib
import csv
import gzip
import io
from pathlib import Path
from statistics import median

from bend8_isolate import NAMES, orders

import continuation
import range14
import trough7
from compare import short_timing
from wide import HERE, check_prefix, describe, missed, path

ROOT = HERE / "bend8"
PRIOR = trough7.ROOT
IDS = trough7.FOLLOW_UP
FOLLOW_UP = (3202, 3237, 3297, 20763, 20776, 20799)
MISSES = {(320, 16, 20670), *((640, 16, i) for i in IDS)}


def cases():
    with contextlib.redirect_stdout(io.StringIO()):
        earlier = trough7.study(PRIOR)[0]
    parts = [earlier, *(trough7.read(PRIOR, name)
                        for name in ("fresh", "independent", "holdout", "separate"))]
    old = continuation.combine(parts)[1]
    if len(old) != 7800 or missed(old, False) != MISSES:
        raise ValueError("unexpected previous cohort")
    yield from sorted(old.items())


def studies():
    high = (320, 640)
    wide = (640,)
    weier = (16,)
    sample = range(3201, 3251)
    prior = trough7.studies()
    return {
        "replay320": ((320,), weier, (20670,), 1, False, 1024),
        "replay640": (wide, weier, IDS, 1, False, 1024),
        "scaled640": (wide, weier, IDS, 1, True, 1024),
        "extension640": (wide, weier, sorted((*IDS, 1830, *prior["extension640"][2])), 1, False, 4096),
        "extension320": ((320,), weier, sorted((861, 20670, *prior["extension320"][2])), 1, False, 4096),
        "fresh": (high, weier, range(3201, 3301), 1, True, 1024),
        "independent": (high, weier, range(20701, 20801), 1, True, 1024),
        "extra640": (wide, weier, FOLLOW_UP, 1, False, 4096),
        "fixed": prior["fixed"],
        "scaled": prior["scaled"],
        "family": prior["family"],
        "other": (wide, prior["other"][1], range(3201, 3211), 1, True, 1024),
        "live64": (high, weier, sample, 12, False, 64),
        "sphere64": (high, (1,), sample, 12, False, 64),
        "short": (high, weier, sample, 12, False, 128),
        "live256": (high, weier, sample, 16, False, 256),
        "repeat256": (wide, weier, range(3251, 3301), 16, False, 256),
    }


def read(root, name):
    return range14.read(root, name, studies()[name])


def study(root):
    def combined(folder, name):
        # At 320D the scaled and fixed budgets are both 1,024.
        return continuation.combine([read(folder, "replay320"), read(folder, name)])

    return range14.study(root, reference_cases=cases, misses=MISSES, reader=combined)


def diagnostics(previous, extended, changes):
    """Independently recover the first changed batch from the common measurements."""
    import benchmark
    import numpy as np

    def check(key, trial, points, n):
        if n + 1 != changes[key]:
            raise ValueError(f"unexpected first change on {key}")
        values = np.asarray(trial.values[:n])
        winner = points[values.argmin()]
        center = points[n - 1]
        batch = points[n:n + 16]
        if n == 128:
            prior = values[:64].min()
            records = np.diff(np.minimum.accumulate(values)[63:]) < 0
            if not (values[63] == prior and records.sum() == 1 and (values[64:] < prior).sum() > 1):
                raise ValueError("unexpected record count after the first window")
            center = (winner + points[0]) // 2
            steps, radius = 0, 0.045
        elif n == 81:
            center = (winner + center) // 2
            steps, radius = 1, 0.035
        elif n == 114:
            # A partial fit at 128 is never a probe.
            batch = np.concatenate((points[n:127], points[128:131]))
            p2 = values[80:96].min()
            p3 = values[97:113].min()
            steps, radius = 3, 0.035 if p3 < p2 else 0.045
        elif n == 132:
            if not (values[131] < values[127] < values[113] < values[96]
                    and values[113] < values[97:113].min()):
                raise ValueError("expected consecutive improvements through the preview")
            steps, radius = 4, 0.04
        elif n == 166:
            center = winner
            steps, radius = 6, 0.04
        elif n == 384:
            center = (points[0] + winner) // 2
            steps, radius = 0, 0.04
        elif n == 656:
            steps, radius = 16, 0.045
        else:
            raise ValueError(f"unrecognized switch on {key}")
        step = round(benchmark.MAX * (radius / (1 + 4 * (17 * steps / key[0]))))
        center = center.astype(np.int64)
        for side in (np.maximum(center - step, 0), np.minimum(center + step, benchmark.MAX)):
            if not np.all((batch == side).sum(axis=0) == 8):
                raise ValueError(f"unbalanced probes after {n} on {key}")

    continuation.replay_changes(previous, extended, changes, check=check)


def isolated(root):
    """Check three independent builds, timed in every execution order."""
    file = path(root, "isolated")
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
        times = []
        for row, order in zip(csv.DictReader(data), orders(), strict=True):
            elapsed = [int(row[v]) for v in NAMES]
            if row["order"] != " ".join(order) or min(elapsed) <= 0:
                raise ValueError("invalid independent build timings")
            times.append(elapsed)
    print("Isolated builds", len(times), "groups of five, median microseconds per search")
    for i, name in enumerate(NAMES):
        print(name, round(median(t[i] for t in times) / 5000, 3))
    for i, j in ((1, 0), (2, 0), (2, 1)):
        ratios = [t[i] / t[j] for t in times]
        by_order = [median(r for r, o in zip(ratios, orders())
                           if (o.index(NAMES[i]) < o.index(NAMES[j])) == first)
                    for first in (True, False)]
        print(NAMES[i], "/", NAMES[j], round(median(ratios), 4),
              "earlier / later", *(round(x, 4) for x in by_order))


def controls(root):
    specs = studies()
    range14.suite(root, PRIOR, specs)
    for name in ("live64", "sphere64", "short", "live256", "repeat256"):
        range14.unchanged(root, name, specs[name])
        short_timing([path(root, name)], intervals=True)
    short_timing([path(root, name) for name in ("live256", "repeat256")], intervals=True)
    variants = (("single", 5, 2), ("policy-overhead", 5, 2),
                ("move-overhead", 5, 2), ("eight-overhead", 5, 3),
                ("four-overhead", 5, 3), ("four-single", 5, 2))
    range14.native(root, variants=variants)
    isolated(root)


def audit(root=ROOT, replay=None):
    earlier, changes = study(root)
    extended = range14.extensions(root, earlier, reader=read)
    new = continuation.combine([read(root, n) for n in ("fresh", "independent")])
    describe("Held out", new)
    combined = continuation.combine([earlier, new])
    follow_up = read(root, "extra640")
    if missed(combined[1], False) != follow_up[1].keys():
        raise ValueError("missing follow-up for a new miss")
    for short, long in zip(combined, follow_up):
        for key, row in long.items():
            check_prefix(short[key], row)
    describe("New misses through 4096", follow_up)
    describe("Combined", combined)
    for n in (256, 320, 512, 640, 768, 896, 960, 1024, 2048):
        print("Budget", n, *(sum(0 < int(v["n50"] or 0) <= n for v in run.values())
                              for run in combined))
    range14.timing(root, earlier, MISSES, repeats=24)
    controls(root)
    if replay:
        diagnostics(replay, extended, changes)
    return combined


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
