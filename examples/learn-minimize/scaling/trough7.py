"""Audit the short-budget runs and the seven 640D Weierstrass misses."""

import argparse
import contextlib
import io
from pathlib import Path

import continuation
import horizon5
import range14
from compare import short_timing, validation_runs
from wide import HERE, check_prefix, describe, missed, path, results

ROOT = HERE / "trough7"
PRIOR = horizon5.ROOT
IDS = horizon5.FOLLOW_UP
MISSES = {(640, 16, i) for i in IDS}
FOLLOW_UP = (3117, 3134, 3182, 20509, 20527, 20571, 20648)


def cases():
    with contextlib.redirect_stdout(io.StringIO()):
        earlier = horizon5.study(PRIOR)[0]
    parts = [earlier, *(horizon5.read(PRIOR, name) for name in ("fresh", "independent"))]
    old = continuation.combine(parts)[1]
    if len(old) != 7000 or missed(old, False) != MISSES:
        raise ValueError("unexpected previous cohort")
    yield from sorted(old.items())


def studies():
    # Dimensions, functions, instances, repeats, scaled, fixed cap.
    high = (320, 640)
    wide = (640,)
    weier = (16,)
    sample = range(3001, 3051)
    prior = horizon5.studies()
    return {
        "replay640": (wide, weier, IDS, 1, False, 1024),
        "scaled640": (wide, weier, IDS, 1, True, 1024),
        "extension640": (wide, weier, sorted((*IDS, 3038, 3056, *prior["extension640"][2])), 1, False, 4096),
        "extension320": prior["extension320"],
        "fresh": (high, weier, range(3001, 3101), 1, True, 1024),
        "independent": (high, weier, range(20501, 20601), 1, True, 1024),
        "holdout": (high, weier, range(3101, 3201), 1, True, 1024),
        "separate": (high, weier, range(20601, 20701), 1, True, 1024),
        "extra640": (wide, weier, FOLLOW_UP, 1, False, 4096),
        "extra320": ((320,), weier, (20670,), 1, False, 4096),
        "fixed": prior["fixed"],
        "scaled": prior["scaled"],
        "family": prior["family"],
        "other": (wide, prior["other"][1], range(3001, 3011), 1, True, 1024),
        "live64": (high, weier, sample, 16, False, 64),
        "sphere64": (high, (1,), sample, 16, False, 64),
        "short": (high, weier, sample, 16, False, 128),
        "live256": (high, weier, sample, 16, False, 256),
        # Single-worker repeats on different instances from the main timing sample.
        **{f"serial{cap}": (high, weier, range(3051, 3071), 8, False, cap)
           for cap in (64, 128, 256)},
    }


def read(root, name):
    return range14.read(root, name, studies()[name])


def study(root):
    return range14.study(root, reference_cases=cases, misses=MISSES, reader=read)


def diagnostics(previous, extended, changes):
    """Reconstruct the next balanced probes using only the common observations."""
    import benchmark
    import numpy as np

    def check(key, trial, points, n):
        if n + 1 != changes[key]:
            raise ValueError(f"unexpected first change on {key}")
        values = trial.values[:n]
        winner = points[np.argmin(values)]
        center = points[n - 1]
        batch = points[n:n + 16]
        if n == 64:
            initial = min(values[:3])
            peak = max(abs(v - initial) for v in values[3:11])
            window = values[13:]
            if not (initial < values[0] and min(values[3:13]) > initial
                    and min(window) < initial - peak and max(window) > initial + peak
                    and np.ptp(window) <= 4 * peak):
                raise ValueError("unexpected corner response")
            center, steps, radius = points[0], 0, 0.045
        elif n == 435:
            rows = np.asarray(values[384:]).reshape(3, 17)
            a, b, c = rows[:, :16].min(axis=1)
            x, y, z = rows[:, -1]
            if not min(values[:384]) < b < c < z < a < y < x:
                raise ValueError("unexpected reversal in the probe winners")
            steps, radius = 3, 0.045
        elif n == 81:
            center, steps, radius = winner, 1, 0.05
        else:
            steps = {114: 3, 166: 6, 268: 12, 336: 16}[n]
            radius = 0.04
            if n == 114:
                # The partial fit at call 128 is separate from the probes.
                batch = np.concatenate((points[n:127], points[128:131]))
            if n == 166:
                center = (winner + center) // 2
        step = round(benchmark.MAX * (radius / (1 + 4 * (17 * steps / key[0]))))
        center = center.astype(np.int64)
        for side in (np.maximum(center - step, 0), np.minimum(center + step, benchmark.MAX)):
            if not np.all((batch == side).sum(axis=0) == 8):
                raise ValueError(f"unbalanced probes after call {n} on {key}")

    continuation.replay_changes(previous, extended, changes, check=check)


def rejected_pilot(root, reviewed):
    """Keep the rejected sample separate from comparisons that must never lose ground."""
    old, pilot = validation_runs(path(root, "pilot"), functions=(16,), instances=range(3001, 3101))
    if any(results(row) != results(reviewed[0][key]) for key, row in old.items()):
        raise ValueError("pilot baseline differs from the retest")
    losses = {key: int(row["worse_prefixes"]) for key, row in pilot.items()
              if int(row["worse_prefixes"])}
    if losses != {(640, 16, 3038): 89, (640, 16, 3056): 1475}:
        raise ValueError("unexpected pilot losses")
    for key, count in sorted(losses.items()):
        if int(reviewed[1][key]["better_prefixes"]):
            raise ValueError(f"expected the baseline path on {key}")
        print("Rejected pilot", key[2], "worse", count, "after retest", 0)


def controls(root):
    specs = studies()
    range14.suite(root, PRIOR, specs)
    for name in ("live64", "sphere64", "short", "live256", "serial64", "serial128", "serial256"):
        range14.unchanged(root, name, specs[name])
        short_timing([path(root, name)], intervals=True)
    range14.native(root, variants=(("single", 5, 2), ("policy-overhead", 5, 2)), focus=(320, 64))


def audit(root=ROOT, replay=None):
    earlier, changes = study(root)
    reviewed = continuation.combine([read(root, n) for n in ("fresh", "independent")])
    describe("First additional sample", reviewed)
    rejected_pilot(root, reviewed)
    earlier = continuation.combine([earlier, reviewed])
    extended = range14.extensions(root, earlier, reader=read)
    new = continuation.combine([read(root, n) for n in ("holdout", "separate")])
    describe("Held out", new)
    combined = continuation.combine([earlier, new])
    follow_up = continuation.combine([read(root, n) for n in ("extra320", "extra640")])
    if missed(combined[1], False) != follow_up[1].keys():
        raise ValueError("missing follow-up for a new miss")
    for short, long in zip(combined, follow_up):
        for key, row in long.items():
            check_prefix(short[key], row)
    describe("New misses through 4096", follow_up)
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
