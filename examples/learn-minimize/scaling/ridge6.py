"""Check the six 640D recoveries against the earlier, extended and unseen cases."""

import argparse
import contextlib
import io
from pathlib import Path

import bend8
import continuation
import range14
import ridge6_layout
from compare import short_timing
from wide import HERE, check_prefix, describe, missed, path

ROOT = HERE / "ridge6"
PRIOR = bend8.ROOT
IDS = bend8.FOLLOW_UP
FOLLOW_UP = (3302, 3313, 3357, 3365, 20823, 20835, 20850)
MISSES = {(640, 16, i) for i in IDS}


def cases():
    with contextlib.redirect_stdout(io.StringIO()):
        history = bend8.study(PRIOR)[0]
    parts = [history, *(bend8.read(PRIOR, name) for name in ("fresh", "independent"))]
    old = continuation.combine(parts)[1]
    if len(old) != 8200 or missed(old, False) != MISSES:
        raise ValueError("unexpected previous cohort")
    yield from sorted(old.items())


def studies():
    high = (320, 640)
    wide = (640,)
    weier = (16,)
    sample = range(3301, 3351)
    prior = bend8.studies()
    return {
        "replay640": (wide, weier, IDS, 1, False, 1024),
        "scaled640": (wide, weier, IDS, 1, True, 1024),
        "extension640": (wide, weier, sorted((*IDS, 2045, 2205, *prior["extension640"][2])), 1, False, 4096),
        "extension320": prior["extension320"],
        "fresh": (high, weier, range(3301, 3401), 1, True, 1024),
        "independent": (high, weier, range(20801, 20901), 1, True, 1024),
        "extra640": (wide, weier, FOLLOW_UP, 1, False, 4096),
        "fixed": prior["fixed"],
        "scaled": prior["scaled"],
        "family": prior["family"],
        "other": (wide, prior["other"][1], range(3301, 3311), 1, True, 1024),
        "live64": (high, weier, sample, 16, False, 64),
        "sphere64": (high, (1,), sample, 12, False, 64),
        "short": (high, weier, sample, 12, False, 128),
        "live256": (high, weier, sample, 12, False, 256),
        "repeat256": (wide, weier, range(3351, 3401), 12, False, 256),
    }


def read(root, name):
    return range14.read(root, name, studies()[name])


def study(root):
    return range14.study(root, reference_cases=cases, misses=MISSES, reader=read)


def diagnostics(previous, extended, changes):
    """Check the proposed center, radius and sign balance after each switch."""
    import benchmark
    import numpy as np

    def check(key, trial, points, n):
        if n + 1 != changes[key]:
            raise ValueError(f"unexpected first change on {key}")
        values = np.asarray(trial.values[:n])
        winner = points[values.argmin()]
        mid = values[0]
        if n == 128:
            base = min(values[:3])
            peak = max(abs(values[3:11] - base))
            early, recent = values[13:64], values[64:]
            if not (base < mid and peak < base - min(values[11:13]) <= 8 * peak
                    and np.ptp(early) <= 4 * peak and min(recent) < min(early)
                    and (recent - base > 4 * peak).sum() >= 2):
                raise ValueError("missing repeated setbacks after a narrow window")
            center, steps, radius = (points[0] + winner) // 2, 0, 0.035
        elif n == 81:
            if not (min(values[11:13]) > max(values[:3])
                    and min(values[64:80]) > values[80] > mid):
                raise ValueError("missing failed joint steps")
            center, steps, radius = winner, 1, 0.035
        elif n == 97:
            a, b = values[64:80], values[80:96]
            if not ((b < mid).sum() > 2 * (a < mid).sum()
                    and min(a) < values[96] < min(b)):
                raise ValueError("unexpected second fit after a skipped fit")
            center, steps, radius = winner, 2, 0.04
        elif n == 132:
            if not (values.argmin() == 127
                    and values[131] < values[96] < min(values[:64]) < values[113]
                    < min(values[80:96]) < min(values[97:113])):
                raise ValueError("missing preview and full-fit recovery")
            center, steps, radius = (winner + points[131]) // 2, 4, 0.04
        elif n == 418:
            if not (368 <= values.argmin() < 384 and values[417] < values[400] < mid
                    and mid - values[417] < (mid - values.min()) / 8
                    and (values[384:400] < mid).sum() <= 8):
                raise ValueError("unexpected retention after delayed start")
            center, steps, radius = (winner + points[0]) // 2, 2, 0.045
        else:
            raise ValueError(f"unrecognized switch on {key}")
        step = round(benchmark.MAX * (radius / (1 + 4 * (17 * steps / key[0]))))
        center = center.astype(np.int64)
        for side in (np.maximum(center - step, 0), np.minimum(center + step, benchmark.MAX)):
            if not np.all((points[n:n + 16] == side).sum(axis=0) == 8):
                raise ValueError(f"unbalanced probes after {n} on {key}")

    continuation.replay_changes(previous, extended, changes, check=check)


def controls(root):
    specs = studies()
    range14.suite(root, PRIOR, specs)
    for name in ("live64", "sphere64", "short", "live256", "repeat256"):
        range14.unchanged(root, name, specs[name])
        short_timing([path(root, name)], intervals=True)
    short_timing([path(root, name) for name in ("live256", "repeat256")], intervals=True)
    range14.native(root, variants=(("single", 5, 2), ("policy-overhead", 5, 2),
                                   ("axes-overhead", 5, 3)))
    bend8.isolated(root)
    ridge6_layout.audit(root)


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
    for n in (256, 512, 576, 640, 768, 896, 960, 1024, 2048):
        print("640D budget", n, *(sum(k[0] == 640 and 0 < int(row["n50"] or 0) <= n
                                       for k, row in run.items()) for run in combined))
    for budget in (640, 768, 896, 1024):
        previous, current = ([min(budget, int(run[k]["n50"] or budget)) for k in MISSES]
                             for run in earlier)
        print("Stop at target or", budget, "calls", sum(previous), sum(current))
        range14.timing(root, earlier, MISSES, repeats=24 if budget == 1024 else 12, budget=budget)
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
