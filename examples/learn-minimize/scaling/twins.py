"""Audit the two 640D misses after the 4,600-case Weierstrass study."""

import argparse
import tempfile
from itertools import accumulate
from pathlib import Path

import continuation
import rebound
import sweep
import turns
from compare import overhead, short_timing, validation_runs
from summarize import check_trial, remaining
from wide import HERE, check_prefix, controls, describe, missed, paired, path, results

ROOT = HERE / "twins"
FRESH = range(2301, 2351)
EXTRA = range(2351, 2401)
MISSES = {(640, 16, i) for i in (2271, 2277)}


def study(root):
    blocks = [("weier-a", range(1, 1101)), ("weier-b", range(1101, 2201)),
              ("fresh", sweep.FRESH), ("extra", sweep.EXTRA)]
    runs, losses = continuation.compare_study(root, sweep.ROOT, blocks, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected previous misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) | {k for k, r in after.items()
                                               if int(r["better_prefixes"])}):
        print("Known" if key[2] < FRESH.start else "Held out", key,
              "old and new first hit", before[key]["n50"] or "-", after[key]["n50"] or "-",
              "gap closed at fixed cap", *(round(100 * (1 - float(r[key]["gap1024"])), 3)
                                            for r in runs))
    return runs, losses


def extensions(root, runs):
    """Keep follow-up calls separate from the scaled and fixed totals."""
    for name, d, ids in [("extension320", 320, sweep.SMALL), ("extension640", 640, (2126,)),
                         ("pending640", 640, (2347,))]:
        def load(folder):
            return paired(path(folder, name), 1, dimensions=(d,), functions=(16,),
                          instances=ids, scaled=False, budget=4096)

        extended = load(root)
        prior = load(sweep.ROOT)[1] if name.startswith("extension") else {}
        for key in sorted(extended[0]):
            for short, long in zip(runs, extended):
                check_prefix(short[key], long[key])
            if key in prior and results(prior[key]) != results(extended[0][key]):
                raise ValueError(f"changed previous 4096-call result on {key}")
            print("Extended to 4096", key, "first hit",
                  *(r[key]["n50"] or "-" for r in extended),
                  "gap closed", *(round(100 * (1 - remaining(r[key])), 3) for r in extended),
                  "better", extended[1][key]["better_prefixes"])


def pilots(root, runs):
    """Check the two rejected changes independently of the accepted search."""
    for name in ("early", "broad"):
        old, trial = validation_runs(path(root, name), dimensions=(640,), functions=(16,),
                                     instances=(2059, 2089, 2271, 2277))
        for key, row in sorted(trial.items()):
            check_trial(row)
            if results(old[key]) != results(runs[0][key]):
                raise ValueError(f"changed pilot baseline on {key}")
            print(name, key[2], "previous / pilot / final first hits",
                  old[key]["n50"], row["n50"], runs[1][key]["n50"],
                  "worse", row["worse_prefixes"])


def replay_pending(root, previous):
    """Identify the missed review on the held-out 640D search."""
    import benchmark
    from diagnose import replay
    import paired as runner

    key = 640, 16, 2347
    archive = validation_runs(path(root, "pending640"), dimensions=(640,), functions=(16,),
                              instances=(key[2],), scaled=False, budget=4096)
    with tempfile.TemporaryDirectory() as tmp:
        lib = runner.build(Path(tmp), "previous", previous)
        runner.initialize({"previous": lib}, [key[2]], dimensions=(640,), functions=(16,))
        trial, _ = replay((*key, "Makoto"), archive[0][key])
    values = [round(v * benchmark.SCALE) for v in trial.values]
    peak = max(abs(v - min(values[:3])) for v in values[3:11])
    best = list(accumulate(values, min))
    records = [n + 1 for n in range(13, len(values)) if best[n] < best[n - 1]]
    ranges = [max(values[13:n]) - min(values[13:n]) for n in (64, 256)]
    print(key[2], "range / peak through 64 and 256",
          *(round(span / peak, 3) for span in ranges),
          "records on 14–256", [n for n in records if n <= 256], "last record", records[-1])


def inspect(key, values, points, winner):
    """Reconstruct the first changed batch using only the prior observations."""
    costs = [round(v * 2**48) for v in values]
    midpoint = costs[0]
    prior = min(costs[:64])
    first = costs[64:80]
    provisional = prior < min(first) < midpoint
    # A measured first center costs one call. Otherwise a measured
    # preview fills the gap in batch four.
    second = 96 if provisional else 97
    third = second + 17
    probes = costs[second - 16:second]
    count = sum(x < midpoint for x in first)
    u, v = costs[second], costs[third]
    batches = 4 if provisional else 3
    if not (key[0] > 512 and len(costs) == 64 + 17 * batches
            and min(costs[:56]) > prior and count == sum(x < midpoint for x in probes) <= 1
            and max(prior, u) < min(first + probes) and v < u < midpoint
            and v < min(costs[third - 16:third]) and (not provisional or costs[-1] < v)):
        raise ValueError(f"unexpected center or probe sequence on {key}")
    print(key[2], "local record", costs.index(prior) + 1,
          "wins per batch", count, "provisional", provisional,
          "new center from call", costs.index(min(costs)) + 1)
    return winner, 0.035 / (1 + 4 * (17 * batches / key[0]))


def audit(root, replay=None):
    controls(root, sweep.ROOT)
    other = paired(path(root, "other"), 1, dimensions=(640,),
                   functions=tuple(f for f in range(1, 25) if f != 16), instances=range(2301, 2311))
    describe("Other 640D functions", other)
    runs, losses = study(root)
    extensions(root, runs)
    pilots(root, runs)
    turns.stopping(root, runs, losses)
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
    for label in ("vary", "cold"):
        files = [path(root, label + suffix) for suffix in ("", "-repeat", "-3")]
        for row in overhead(*files, batch_size=5):
            print(label, *row[:3], *(round(v, 4) for v in row[3:]))
    if replay:
        changed = {k for k, row in runs[1].items() if int(row["better_prefixes"])}
        continuation.diagnose(replay, runs, changed, inspect=inspect)
        replay_pending(root, replay)
    return runs, losses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
