"""Measure actual early return on a study's fixed-budget misses using their recorded ceilings."""

import argparse
import csv
import ctypes
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import benchmark
import numpy as np
import plateau
import recall
import rebound
import rescue
import sweep
import turns
import twins
import ninth
import fourlate
import crossing
from continuation import repeat_groups
from wide import path


def build(folder, source):
    (folder / "minimize").mkdir(parents=True)
    for name in ("minimize.rs", "minimize/block.rs"):
        shutil.copyfile(source / name, folder / name)
    shutil.copyfile(plateau.ROOT / "target.rs", folder / "target.rs")
    subprocess.run(["rustc", "-O", "--edition=2021", "--crate-type=cdylib", "target.rs",
                    "-o", "target.so"], cwd=folder, check=True)
    run = ctypes.PyDLL(str(folder / "target.so")).stop_at
    run.argtypes = ctypes.c_size_t, ctypes.c_size_t, ctypes.c_uint64, benchmark.BOX_CALLBACK
    run.restype = ctypes.c_ssize_t
    return run


def measure(run, problem, d, ceiling, expected, budget=1024):
    before = problem.evaluations
    trial = benchmark.Trial(problem, budget)
    row = ctypes.c_double * d
    errors = []
    view = None

    @benchmark.BOX_CALLBACK
    def callback(pointer):
        nonlocal view
        try:
            if view is None:
                view = np.frombuffer(row.from_address(pointer), dtype=np.float64)
            return trial.record(view)
        except BaseException as exc:
            errors.append(exc)
            return math.nan

    calls = run(d, trial.budget, ceiling, callback)
    elapsed = time.perf_counter_ns() - trial.start
    if errors:
        raise errors[0]
    hit = int(expected["n50"] or 0)
    expected_calls = hit if 0 < hit <= budget else -budget
    if (calls != expected_calls or problem.evaluations - before != abs(calls)
            or len(trial.values) != abs(calls)):
        raise ValueError(f"unexpected termination after {calls} calls")
    summary = trial.summary(elapsed)
    if (summary["n50"] != (calls if calls > 0 else None)
            or any(float(expected[k]) != summary[k] for k in ("f0", "fopt"))):
        raise ValueError("unexpected objective or first hit")
    return calls, elapsed // 1000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    studies = {"plateau": plateau.MISSES, "turns": turns.MISSES, "recall": recall.MISSES,
               "rebound": rebound.MISSES, "rescue": rescue.MISSES, "sweep": sweep.MISSES,
               "twins": twins.MISSES, "ninth": ninth.MISSES,
               "fourlate": fourlate.MISSES, "crossing": crossing.MISSES,
               "reconsider": {(320, 16, 20107), (320, 16, 20187), (640, 16, 20112),
                              (640, 16, 2622), (640, 16, 2631), (640, 16, 20132)}}
    parser.add_argument("--study", choices=[*studies, "range14", "horizon5", "trough7", "bend8", "ridge6"], default="plateau",
                        help="Use replay CSVs for this study from the output directory")
    parser.add_argument("--instance", type=int, help="Retime just this instance in the study")
    parser.add_argument("--budget", type=int, default=1024, help="Cap return time trials at 1–1024 calls")
    parser.add_argument("--pairs", type=int, default=16, help="Even number of timed pairs per case")
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--current", type=Path, default=benchmark.SOURCE.parent)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.study == "range14":
        import range14
        studies["range14"] = range14.MISSES
    elif args.study == "horizon5":
        import horizon5
        studies["horizon5"] = horizon5.MISSES
    elif args.study == "ridge6":
        import ridge6
        studies["ridge6"] = ridge6.MISSES
    elif args.study == "bend8":
        import bend8
        studies["bend8"] = bend8.MISSES
    elif args.study == "trough7":
        import trough7
        studies["trough7"] = trough7.MISSES
    cases = [key for key in sorted(studies[args.study])
             if args.instance is None or key[2] == args.instance]
    if not cases:
        parser.error("instance is outside this study")
    if not 1 <= args.budget <= 1024:
        parser.error("budget must fit the 1,024-call reference run")
    if args.pairs <= 0 or args.pairs % 2:
        parser.error("--pairs must be positive and even")
    with tempfile.TemporaryDirectory() as tmp, args.out.open("x", newline="") as file:
        old = build(Path(tmp) / "old", args.previous)
        new = build(Path(tmp) / "new", args.current)
        output = csv.writer(file, lineterminator="\n")
        output.writerow(["d", "instance", "repeat", "first", "ceiling", "previous_calls",
                         "current_calls", "previous_us", "current_us"])
        for index, (d, f, i) in enumerate(cases):
            suite = benchmark.cocoex.Suite("bbob-largescale", f"instances:{i}",
                                           f"dimensions: {d} function_indices: {f}")
            problem = suite.get_problem_by_function_dimension_instance(f, d, i)
            refs = repeat_groups(path(args.out.parent, f"replay{d}"))
            rows = [refs[i, version][1] for version in ("previous", "current")]
            threshold = (float(rows[0]["f0"]) + float(rows[0]["fopt"])) / 2
            ceiling = 1024 * benchmark.SCALE + math.floor(threshold * benchmark.SCALE)
            # Warm up each version, then reverse the order on every pair.
            for n in range(args.pairs + 1):
                order = [0, 1] if (index + n) % 2 else [1, 0]
                pair = {j: measure((old, new)[j], problem, d, ceiling, rows[j], args.budget)
                        for j in order}
                if n:
                    output.writerow([d, i, n, ("previous", "current")[order[0]], ceiling,
                                     pair[0][0], pair[1][0], pair[0][1], pair[1][1]])
                    file.flush()
            del problem
            print(d, i, "complete", flush=True)


if __name__ == "__main__":
    main()
