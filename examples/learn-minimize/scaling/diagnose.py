"""Replay archived losses or diagnose the wide Weierstrass search."""

import argparse
import subprocess
import tempfile
from pathlib import Path

import benchmark
import numpy as np
from compare import holdout_runs, validation_runs
from paired import build
from summarize import read_trials


class Trace(benchmark.Trial):
    def __init__(self, problem, budget):
        super().__init__(problem, budget)
        self.points = []

    def record(self, x):
        # Recover grid coordinates for the diagnostic outside timing studies.
        self.points.append(np.rint((x + 5.) * (benchmark.MAX / 10.)).astype(np.uint64))
        return super().record(x)


def replay(key, archived, recorder=benchmark.Trial):
    d, f, instance, solver = key
    problem = benchmark.suite.get_problem_by_function_dimension_instance(f, d, instance)
    trial = recorder(problem, int(archived["budget"]))
    benchmark.solve(solver, trial, d, int(archived["seed"]))
    for field, value in trial.summary(trial.elapsed[-1]).items():
        if field.startswith("us") or field == "duration_us":
            continue
        if archived[field] != ("" if value is None else str(value)):
            raise ValueError(f"replay disagrees with archive at {key}, {field}")
    optimum = float(archived["fopt"])
    gaps = (np.minimum.accumulate(trial.values) - optimum) / (trial.values[0] - optimum)
    return trial, gaps


def adaptive_moves(trial):
    # Match the bridge's Q48 cost differences. Either corner can beat the midpoint.
    scores = [round(v * benchmark.SCALE) for v in trial.values]
    anchor = min(scores[:3])
    corner = max(scores[1:3]) - anchor
    peak = max(abs(y - anchor) for y in scores[3:11])
    d = len(trial.points[0])
    ratio = d * peak / corner

    # A winning probe can change the incumbent mid-group. Look for the two
    # wide distances from any earlier incumbent, counting each query once.
    # Widening only occurs on the first two sweeps (groups of 8 then 4,
    # each with at most two joint trials).
    limit = 3 + 2 * d + 2 * ((d + 7) // 8 + (d + 3) // 4)
    points = np.asarray(trial.points[:limit], dtype=np.int64)
    best = np.minimum.accumulate(scores[:limit])
    won = np.r_[True, best[1:] < best[:-1]]
    wide = 0
    for n, point in enumerate(points):
        delta = np.abs(points[:n][won[:n]] - point)
        single = delta[np.count_nonzero(delta, axis=1) == 1]
        if ((single == benchmark.MAX // 3) | (single == benchmark.MAX // 6)).any():
            wide += 1
    return ratio, wide


def diagnose_adaptive(losses):
    rows = read_trials(benchmark.HERE / "adaptive/trials.csv.gz", full=True)
    remaining = [k for k in losses if not rows[k]["n50"]]
    print(f"{len(remaining)} remaining misses after adaptive probing")
    print("d f instance peak_times_d/corner wide_moves closed_at_512 closed_at_1024")
    gaps = []
    for key in remaining:
        trial, gap = replay(key, rows[key], Trace)
        ratio, wide = adaptive_moves(trial)
        print(*key[:3], f"{ratio:.3f}", wide, f"{1 - gap[511]:.2%}", f"{1 - gap[-1]:.2%}")
        gaps.append(gap)
    gaps = np.array(gaps)
    gains = -np.diff(gaps[:, 511:], axis=1)
    gains = gains[gains > 0]
    print(f"Calls 513–1024 made {len(gains)} improvements, median {100 * np.median(gains):.4f}"
          " percentage points of the initial gap")
    print(f"Mean closure {1 - gaps[:, 511].mean():.2%} at 512,"
          f" {1 - gaps[:, -1].mean():.2%} at 1024")


def diagnose_walsh():
    adaptive, walsh = (read_trials(benchmark.HERE / name / "trials.csv.gz", full=True)
                       for name in ("adaptive", "walsh"))
    losses = sorted(k for k in adaptive if k[3] == "Makoto" and adaptive[k]["n50"]
                    and not walsh[k]["n50"])
    print(f"{len(losses)} misses introduced by the Walsh search")
    print("d f instance start peak_times_d/corner last_improvement idle_calls closed_at_cap")
    for key in losses:
        trial, gap = replay(key, walsh[key])
        scores = [round(v * benchmark.SCALE) for v in trial.values]
        start = int(np.argmin(scores[:3]))
        peak = max(abs(y - scores[start]) for y in scores[3:11])
        corner = max(abs(y - scores[start]) for y in scores[1:3])
        last = int(np.argmin(scores)) + 1
        print(*key[:3], ("center", "lower", "upper")[start],
              f"{key[0] * peak / max(1, corner):.2f}", last, len(scores) - last,
              f"{1 - gap[-1]:.2%}")


def diagnose_weierstrass(root, source):
    """Count differences from the best point available before each query."""
    print("version d instance n50 single_axis_after_64 dense_after_64 first_dense "
          "pct_at_64 pct_at_256 pct_at_512 pct_at_cap")
    for name, folder, src in [("previous", "ray", source),
                              ("current", ".", benchmark.SOURCE.parent)]:
        rows = read_trials(benchmark.HERE / folder / "trials.csv.gz", full=True)
        benchmark.initialize(build(root, name, src))
        for d in (320, 640):
            stats = []
            for i in range(11, 16):
                key = d, 16, i, "Makoto"
                trial, gap = replay(key, rows[key], Trace)
                scores = [round(v * benchmark.SCALE) for v in trial.values]
                points = np.asarray(trial.points)
                best = 0
                changes = []
                for n in range(1, len(points)):
                    if n >= 64:
                        changes.append(np.count_nonzero(points[n] != points[best]))
                    if scores[n] < scores[best]:
                        best = n
                single = sum(n == 1 for n in changes)
                dense = [i + 65 for i, n in enumerate(changes) if n >= d // 2]
                closed = 100 * (1 - gap[[63, 255, 511, -1]])
                stats.append([single, len(dense), *closed])
                print(name, d, i, rows[key]["n50"] or "-", single, len(dense),
                      dense[0] if dense else "-", *(round(v, 2) for v in closed))
            print(name, d, "means", *np.mean(stats, axis=0).round(2))


def diagnose_recovery(root, source):
    """Compare observed switch conditions and the full proposal prefixes."""
    before, after = holdout_runs(benchmark.HERE / "recovery/holdout.csv.gz")
    misses = sorted(k for k, row in before.items()
                    if not row["n50"] or int(row["n50"]) > 1024)
    previous = {}
    print("version d instance range64/peak wins256 range256/peak first_recovery "
          "closed_at_512 closed_at_1024 closed_at_cap n50")
    for name, src, rows in [("previous", source, before),
                            ("current", benchmark.SOURCE.parent, after)]:
        benchmark.initialize(build(root, name, src))
        benchmark.suite = benchmark.cocoex.Suite("bbob-largescale", "instances:86-135", "")
        for key in misses:
            trial, gaps = replay((*key, "Makoto"), rows[key], Trace)
            points = np.asarray(trial.points)
            if name == "previous":
                previous[key] = points[:256].copy()
            elif not np.array_equal(points[:256], previous[key]):
                raise ValueError(f"changed early proposals on {key}")
            costs = [round(v * benchmark.SCALE) for v in trial.values]
            peak = max(abs(v - min(costs[:3])) for v in costs[3:11])
            def variation(end):
                window = costs[13:end]
                return round((max(window) - min(window)) / max(1, peak), 3)
            best = min(costs[:13])
            wins = 0
            for cost in costs[13:256]:
                if cost < best:
                    wins += 1
                    best = cost
            radius = round(benchmark.MAX * 0.045)
            center = points[0].astype(np.int64)
            if key[0] <= 384:
                winner = np.argmin(costs[:256])
                center = (center + points[winner].astype(np.int64)) // 2
            offsets = np.abs(points.astype(np.int64) - center)
            recovery = np.flatnonzero((offsets == radius).all(axis=1))
            print(name, key[0], key[2], variation(64), wins, variation(256),
                  recovery[0] + 1 if recovery.size else "-",
                  *(round(100 * (1 - gaps[j]), 2) for j in (511, 1023, -1)),
                  rows[key]["n50"] or "-")


def diagnose_blend(root, source):
    """Locate the exchanged measurement and verify the original path resumes."""
    pairs = validation_runs(benchmark.HERE / "blended/replay-times.csv.gz", dimensions=(640,),
                            functions=(16,), instances=(230, 302), scaled=False)
    runs = []
    for name, src, rows in zip(("previous", "current"), (source, benchmark.SOURCE.parent), pairs):
        benchmark.initialize(build(root, name, src))
        benchmark.suite = benchmark.cocoex.Suite("bbob-largescale", "instances:230,302", "")
        runs.append({key: replay((*key, "Makoto"), row, Trace) for key, row in rows.items()})
    print("D i skipped inserted first_hits_below_midpoint second_hits_below_midpoint "
          "previous_closed current_closed better_prefixes")
    for key in sorted(pairs[0]):
        (old, a), (new, b) = [run[key] for run in runs]
        x, y = np.asarray(old.points), np.asarray(new.points)
        changed = np.flatnonzero(np.any(x != y, axis=1))
        skip, insert = changed[0], changed[-1]
        start = next(i for i in (64, 384) if np.all(
            np.abs(x[i].astype(np.int64) - benchmark.SCALE // 2) == round(0.035 * benchmark.MAX)))
        if not (np.array_equal(x[skip+1:insert+1], y[skip:insert])
                and np.array_equal((x[insert] + x[insert-4*17]) // 2, y[insert])
                and np.all(b <= a)):
            raise ValueError(f"invalid blend replay for {key}")
        scores = [round(v * benchmark.SCALE) for v in old.values]
        better = [sum(v < scores[0] for v in scores[i:i+16]) for i in (start, skip-16)]
        print(key[0], key[2], skip+1, insert+1, *better,
              round(100*(1-a[-1]), 4), round(100*(1-b[-1]), 4), sum(b < a))


def diagnose_reversal(root, source):
    """Verify the first changed batch and all subsequent incumbent values."""
    key = 640, 16, 385
    pairs = validation_runs(benchmark.HERE / "retraced/audit.csv.gz", functions=(16,),
                            instances=range(136, 386))
    runs = []
    for name, src, rows in zip(("previous", "current"), (source, benchmark.SOURCE.parent), pairs):
        benchmark.initialize(build(root, name, src))
        benchmark.suite = benchmark.cocoex.Suite("bbob-largescale", "instances:385", "")
        trial, gaps = replay((*key, "Makoto"), rows[key], Trace)
        points = np.asarray(trial.points, dtype=np.int64)
        runs.append((points, gaps))
        # The fourth batch starts from the third or the second measured center.
        center, decay = (435, 2) if name == "previous" else (418, 4)
        step = round(benchmark.MAX * (0.035 / (1 + decay * 51 / key[0])))
        origin = points[center - 1]
        probes = points[435:451]
        high = probes == np.minimum(origin + step, benchmark.MAX)
        low = probes == np.maximum(origin - step, 0)
        if not (np.all(high | low) and np.all(high.sum(axis=0) == 8)):
            raise ValueError(f"unexpected {name} fourth batch")
        gain = 385 + np.flatnonzero(gaps[384:] < gaps[383])[0]
        print(name, "anchor", center, "first gain after switch", gain,
              "n50", rows[key]["n50"], "percent closed at 512, 1024, 2048",
              *(round(100 * (1 - gaps[i-1]), 4) for i in (512, 1024, 2048)))
    (x, a), (y, b) = runs
    changed = np.flatnonzero(np.any(x != y, axis=1))
    if (not changed.size or changed[0] != 435 or np.any(b > a)
            or sum(b < a) != int(pairs[1][key]["better_prefixes"])):
        raise ValueError("incorrect divergence or incumbent sequence")
    values = np.asarray(trial.values)
    gap = values[0] - float(pairs[1][key]["fopt"])
    print("last incumbent before switch", np.argmin(values[:384]) + 1,
          "probes beating midpoint", *(sum(values[i:i+16] < values[0]) for i in (384, 401)))
    print("percent closed by centers 401, 418, 435",
          *(round(100 * (values[0] - values[i-1]) / gap, 4) for i in (401, 418, 435)))
    print("first change", changed[0] + 1, "better", sum(b < a), "worse", sum(b > a))


def diagnose_regroup(root, source):
    """Check the reversal signal, switch timing, and every incumbent through the cap."""
    keys = [(640, 16, i) for i in (400, 416)]
    pairs = validation_runs(benchmark.HERE / "audit.csv.gz", functions=(16,),
                            instances=range(136, 486))
    before = {}
    for name, src, rows in zip(("previous", "current"), (source, benchmark.SOURCE.parent), pairs):
        benchmark.initialize(build(root, name, src))
        benchmark.suite = benchmark.cocoex.Suite("bbob-largescale", "instances:400,416", "")
        for key in keys:
            trial, gaps = replay((*key, "Makoto"), rows[key], Trace)
            points = np.asarray(trial.points, dtype=np.int64)
            # Batch 13 begins at the same measured center for both searches.
            center = points[267]
            step = round(benchmark.MAX * (0.035 / (1 + (2 if name == "previous" else 4) * 204 / key[0])))
            probes = points[268:284]
            high = probes == np.minimum(center + step, benchmark.MAX)
            low = probes == np.maximum(center - step, 0)
            if not (np.all(high | low) and np.all(high.sum(axis=0) == 8)):
                raise ValueError(f"unexpected {name} probes on {key}")
            print(name, key[2], "n50", rows[key]["n50"], "percent closed at 256, 512, 1024, 2048",
                  *(round(100 * (1 - gaps[i-1]), 4) for i in (256, 512, 1024, 2048)))
            if name == "previous":
                before[key] = points, gaps
                continue
            old, prior = before[key]
            changed = np.flatnonzero(np.any(points != old, axis=1))
            better = np.count_nonzero(gaps < prior)
            if (not changed.size or changed[0] != 268 or np.any(gaps > prior)
                    or better != int(rows[key]["better_prefixes"])):
                raise ValueError(f"incorrect divergence or incumbent sequence on {key}")
            # The first center can be provisional. In that case the first
            # 16 probes are followed immediately by the next 16 probes.
            scores = [round(v * benchmark.SCALE) for v in trial.values]
            sweep = min(scores[:64])
            first = min(scores[64:80])
            second = 97 - int(sweep < first < scores[0])
            third = second + 17
            peaks = [first, min(scores[second-16:second]), min(scores[third-16:third])]
            if not (peaks[0] > peaks[1] > peaks[2] and scores[second] < sweep
                    and scores[third] > max(scores[second], min(scores[:second]), peaks[2])
                    and 2 * scores[third] > scores[0] + min(scores[second], peaks[2])):
                raise ValueError(f"missing early reversal on {key}")
            improved = np.flatnonzero(gaps < prior)
            print("first changed proposal", changed[0] + 1,
                  "first improved incumbent", improved[0] + 1, "better", better)
            optimum = float(rows[key]["fopt"])
            values = np.asarray(trial.values)
            closed = 100 * (values[0] - values) / (values[0] - optimum)
            print("best before switch, best in each probe batch, centers", second+1, third+1,
                  "percent closed", *np.round([max(closed[:64]), max(closed[64:80]),
                                               max(closed[second-16:second]), max(closed[third-16:third]),
                                               closed[second], closed[third]], 4))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--previous", type=Path, help="Original block source directory")
    source.add_argument("--adaptive", type=Path, help="Adaptive probe source directory")
    source.add_argument("--walsh", type=Path, help="Walsh and coordinate search source")
    source.add_argument("--ray", type=Path, help="Pre-projection source for Weierstrass replay")
    source.add_argument("--projected", type=Path, help="Previous projected search source")
    source.add_argument("--recovery", type=Path, help="Source before the center exchange")
    source.add_argument("--blended", type=Path, help="Source before the delayed fit reversal")
    source.add_argument("--retraced", type=Path, help="Source before the early probe review")
    args = parser.parse_args()
    benchmark.SOLVERS = ("Makoto",)
    if args.retraced:
        with tempfile.TemporaryDirectory() as tmp:
            diagnose_regroup(Path(tmp), args.retraced)
        return
    if args.blended:
        with tempfile.TemporaryDirectory() as tmp:
            diagnose_reversal(Path(tmp), args.blended)
        return
    if args.recovery:
        with tempfile.TemporaryDirectory() as tmp:
            diagnose_blend(Path(tmp), args.recovery)
        return
    if args.projected:
        with tempfile.TemporaryDirectory() as tmp:
            diagnose_recovery(Path(tmp), args.projected)
        return
    if args.ray:
        with tempfile.TemporaryDirectory() as tmp:
            diagnose_weierstrass(Path(tmp), args.ray)
        return
    baseline, blocks = (read_trials(benchmark.HERE / name / "trials.csv.gz", full=True)
                        for name in ("baseline", "blocks"))
    losses = sorted(k for k in baseline if k[3] == "Makoto" and baseline[k]["n50"]
                    and not blocks[k]["n50"])
    print(f"{len(losses)} original block losses")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if args.walsh:
            benchmark.initialize(build(root, "walsh", args.walsh))
            diagnose_walsh()
            return
        if args.adaptive:
            benchmark.initialize(build(root, "adaptive", args.adaptive))
            diagnose_adaptive(losses)
            return
        original = subprocess.check_output(
            ["git", "show", "5d3738a7:crates/makoto-learn/src/minimize.rs"], cwd=benchmark.HERE)
        (root / "minimize.rs").write_bytes(original)
        gaps = {}
        for name, rows, path in [
            ("baseline", baseline, build(root, "baseline", root, files=("minimize.rs",))),
            ("blocks", blocks, build(root, "blocks", args.previous)),
        ]:
            benchmark.initialize(path)
            gaps[name] = np.array([replay(k, rows[k])[1] for k in losses])
            # The first three measurements initialize both searches.
            gains = -np.diff(gaps[name][:, 2:], axis=1)
            gains = gains[gains > 0]
            print(f"{name} made {len(gains)} improvements, median {100 * np.median(gains):.4f}"
                  " percentage points of the initial gap")
    for n in (64, 256, 512):
        a, b = (gaps[name][:, n - 1] for name in ("baseline", "blocks"))
        print(f"After {n} calls, baseline ahead {sum(a < b)}, blocks ahead {sum(b < a)},"
              f" tied {sum(a == b)}")


if __name__ == "__main__":
    main()
