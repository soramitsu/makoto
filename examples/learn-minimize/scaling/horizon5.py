"""Audit the short-budget runs and the five 640D Weierstrass recoveries."""

import argparse
import contextlib
import io
from pathlib import Path

import continuation
import range14
from compare import short_timing
from wide import HERE, check_prefix, describe, missed, path

ROOT = HERE / "horizon5"
PRIOR = range14.ROOT
IDS = (2806, 2807, 2869, 20328, 20363)
MISSES = {(640, 16, i) for i in IDS}
FOLLOW_UP = (2919, 2956, 2986, 20414, 20433, 20445, 20487)


def cases():
    with contextlib.redirect_stdout(io.StringIO()):
        earlier = range14.study(PRIOR)[0]
    parts = [earlier, *(range14.read(PRIOR, name) for name in ("fresh", "independent"))]
    old = continuation.combine(parts)[1]
    if len(old) != 6600 or missed(old, False) != MISSES:
        raise ValueError("unexpected previous cohort")
    yield from sorted(old.items())


def studies():
    # Dimensions, functions, instances, repeats, scaled, fixed cap.
    high = (320, 640)
    wide = (640,)
    weier = (16,)
    sample = range(2901, 2951)
    return {
        "replay640": (wide, weier, IDS, 1, False, 1024),
        "scaled640": (wide, weier, IDS, 1, True, 1024),
        "extension640": (wide, weier, sorted((*IDS, *range14.IDS)), 1, False, 4096),
        "extension320": ((320,), weier, (20107, 20187), 1, False, 4096),
        "fresh": (high, weier, range(2901, 3001), 1, True, 1024),
        "independent": (high, weier, range(20401, 20501), 1, True, 1024),
        "extension-fresh": (wide, weier, FOLLOW_UP, 1, False, 4096),
        "fixed": range14.studies()["fixed"],
        "scaled": range14.studies()["scaled"],
        "family": range14.studies()["family"],
        "other": (wide, [f for f in range(1, 25) if f != 16], range(2901, 2911), 1, True, 1024),
        "live64": ((320,), weier, range(2901, 3001), 24, False, 64),
        "sphere64": ((320,), (1,), range(2901, 3001), 24, False, 64),
        "short": (high, weier, sample, 12, False, 128),
        "live256": (wide, weier, sample, 12, False, 256),
    }


def read(root, name):
    return range14.read(root, name, studies()[name])


def study(root):
    return range14.study(root, reference_cases=cases, misses=MISSES, reader=read)


def diagnostics(previous, extended, changes):
    """Check every incumbent and reconstruct the first changed batch from its prefix."""
    import numpy as np

    def inspect(key, values, points, winner):
        n = len(values)
        if n + 1 != changes[key]:
            raise ValueError(f"unexpected first change on {key}")
        if n in (81, 131):
            batches = 1 if n == 81 else 4
            center = (points[0] + winner) // 2 if n == 81 else points[-1]
            return center, 0.035 / (1 + 4 * (17 * batches / key[0]))
        record = np.diff(np.minimum.accumulate(values), prepend=values[0]) < 0
        wins = record.reshape(-1, 64).sum(axis=1)
        print("Windows", key[2], wins)
        if n == 256:
            return (points[0] + winner) // 2, 0.035
        if n == 384:
            return points[0], 0.05 if wins[2] >= 4 else 0.045
        raise ValueError(f"unexpected review at {n} on {key}")

    continuation.diagnose(previous, extended, changes, inspect=inspect)


def controls(root):
    specs = studies()
    range14.suite(root, PRIOR, specs)
    for name in ("sphere64", "short", "live256"):
        range14.unchanged(root, name, specs[name])
        short_timing([path(root, name)], intervals=True)
    live = specs["live64"]
    repeat = (*live[:2], range(2801, 2901), *live[3:])
    for prefix in ("", "prior-"):
        files = []
        for name, spec in (("live64", live), ("repeat64", repeat)):
            range14.unchanged(root, prefix + name, spec)
            files.append(path(root, prefix + name))
            short_timing(files[-1:], intervals=True)
        short_timing(files, intervals=True)
    variants = (("single", 5, 2), ("chains-overhead", 5, 2),
                ("quarter-overhead", 5, 2), ("uncapped-overhead", 5, 2))
    range14.native(root, variants=variants, focus=(320, 64))


def audit(root=ROOT, replay=None):
    earlier, changes = study(root)
    extended = range14.extensions(root, earlier, reader=read)
    new = continuation.combine([read(root, n) for n in ("fresh", "independent")])
    describe("Held out", new)
    follow_up = read(root, "extension-fresh")
    if missed(new[1], False) != follow_up[1].keys():
        raise ValueError("missing follow-up for a held-out miss")
    for short, long in zip(new, follow_up):
        for key, row in long.items():
            check_prefix(short[key], row)
    describe("Held out through 4096", follow_up)
    combined = continuation.combine([earlier, new])
    describe("Combined", combined)
    for n in (512, 640, 768, 896, 960, 1024, 2048):
        print("640D budget", n, *(sum(k[0] == 640 and 0 < int(v["n50"] or 0) <= n
                                       for k, v in run.items()) for run in combined))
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
