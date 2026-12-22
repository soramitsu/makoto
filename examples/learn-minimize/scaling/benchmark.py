"""Measure first hits on COCO's large-scale BBOB suite. See README.md."""

import argparse
import csv
import ctypes
import hashlib
import itertools
import math
import os
import random
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

import amm_optimizer
import cma
import cocoex
import minionpy
import nlopt
import numpy as np

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[2] / "crates/makoto-learn/src/minimize.rs"
SOLVERS = ("Makoto", "AMM", "L-SRTDE", "diag-CMA", "Subplex", "Random")
DIMS = (20, 40, 80, 160, 320, 640)
TARGETS = (50, 90, 99)
CHECKPOINTS = (64, 128, 256, 512, 1024)
SCALE = 2**48
MAX = SCALE - 1
Q48_LIMIT = 2.**(1024 - 48)
BOX_CALLBACK = ctypes.CFUNCTYPE(ctypes.c_double, ctypes.c_void_p)
CALLBACK = ctypes.CFUNCTYPE(ctypes.c_double, ctypes.POINTER(ctypes.c_uint64))


class BudgetReached(Exception):
    """A solver requested points beyond the cap in its last batch."""


class Trial:
    """Charge each call, including repeats. Score the raw observations offline."""

    def __init__(self, problem, budget):
        self.budget = budget
        self.problem = problem
        self.values = []
        self.elapsed = []
        self.start = time.perf_counter_ns()

    def __call__(self, x):
        q = np.rint((np.clip(x, -5., 5.) + 5.) * (MAX / 10.))
        return self.grid(q)

    def grid(self, q):
        return self.record(q * (10. / MAX) - 5.)

    def record(self, x):
        if len(self.values) >= self.budget:
            raise BudgetReached
        if not self.values and not np.all(x == (SCALE // 2) * (10. / MAX) - 5.):
            raise ValueError("first call must be the upper midpoint")
        value = float(self.problem(x))
        # At |value| >= 16, binary64 spacing is at least 2^-48.
        # Preserve the usual rounding and exceptions outside the safe range.
        score = value if 16. <= abs(value) < Q48_LIMIT else round(value * SCALE) / SCALE
        self.values.append(value)
        self.elapsed.append(time.perf_counter_ns() - self.start)
        return score

    def summary(self, duration):
        best = np.minimum.accumulate(self.values)
        fopt = float(self.problem._best_value)
        if not fopt < best[0] or not np.isfinite(self.values).all():
            raise ValueError("invalid initial gap or nonfinite objective")
        remaining = (best - fopt) / (best[0] - fopt)
        row = dict(budget=self.budget, calls=len(best), f0=best[0], fopt=fopt, best=best[-1],
                   duration_us=duration // 1000)
        for n in CHECKPOINTS:
            row[f"gap{n}"] = remaining[min(n, len(best)) - 1] if n <= self.budget else None
        for target in TARGETS:
            hit = np.flatnonzero(remaining <= (100 - target) / 100)
            row[f"n{target}"] = hit[0] + 1 if hit.size else None
            row[f"us{target}"] = self.elapsed[hit[0]] // 1000 if hit.size else None
        return row


def solve(solver, trial, d, seed):
    zero = np.zeros(d)
    if solver == "Makoto":
        errors = []

        if library.legacy:
            # Frozen adapter for the end-to-end comparison only.
            @CALLBACK
            def evaluate(pointer):
                try:
                    return trial.grid(np.ctypeslib.as_array(pointer, shape=(d,)))
                except BaseException as error:
                    errors.append(error)
                    return math.nan

            calls = library.search(d, trial.budget, evaluate)
        else:
            address = view = None
            row = ctypes.c_double * d

            @BOX_CALLBACK
            def evaluate_box(pointer):
                nonlocal address, view
                try:
                    # Rust owns the row until search_box returns. Only
                    # read the view inside a callback on the same buffer.
                    if not pointer:
                        raise ValueError("missing proposal")
                    if pointer != address:
                        view = np.frombuffer(row.from_address(pointer), dtype=np.float64)
                        address = pointer
                    return trial.record(view)
                except BaseException as error:
                    # ctypes otherwise swallows exceptions at the FFI boundary.
                    errors.append(error)
                    return math.nan

            calls = library.search_box(d, trial.budget, evaluate_box)
        if errors:
            raise errors[0]
        if calls != trial.budget:
            raise RuntimeError(f"unexpected Rust search result {calls}")
    elif solver == "AMM":
        amm_optimizer.minimize(trial, x0=zero, bounds=(-5., 5.), budget=trial.budget, seed=seed)
    elif solver == "L-SRTDE":
        def batch(points):
            return [trial(x) for x in points]

        try:
            minionpy.LSRTDE(batch, [(-5., 5.)] * d, x0=[zero.tolist()],
                            maxevals=trial.budget, seed=seed, options={"population_size": 32}).optimize()
        except BudgetReached:
            # MinionPy can request up to a final partial generation beyond maxevals.
            # All charged points, including that generation's prefix, are in trial.
            pass
    elif solver == "diag-CMA":
        trial(zero)
        es = cma.CMAEvolutionStrategy(zero, 2., {
            "CMA_diagonal": True, "bounds": [-5., 5.], "seed": seed, "verbose": -9,
        })
        while len(trial.values) < trial.budget:
            points = es.ask()[:trial.budget - len(trial.values)]
            scores = [trial(x) for x in points]
            if len(trial.values) < trial.budget:
                es.tell(points, scores)
    elif solver == "Subplex":
        opt = nlopt.opt(nlopt.LN_SBPLX, d)
        opt.set_lower_bounds(-5.)
        opt.set_upper_bounds(5.)
        opt.set_initial_step(2.)
        opt.set_maxeval(trial.budget)
        opt.set_min_objective(lambda x, grad: trial(x))
        try:
            opt.optimize(zero)
        except nlopt.RoundoffLimited:
            pass  # Retain the incumbent and actual call count if progress stalls.
    elif solver == "Random":
        trial(zero)
        rng = np.random.default_rng(seed)
        for _ in range(trial.budget - 1):
            trial.grid(rng.integers(SCALE, size=d, dtype=np.uint64))
    else:
        raise ValueError(solver)


def sources(folder):
    """List a version's solver modules, relative to its source directory."""
    modules = sorted(p for p in (folder / "minimize").glob("*.rs") if p.name != "tests.rs")
    return ["minimize.rs", *(str(p.relative_to(folder)) for p in modules)]


def run_case(d, f, instance, scaled=False, budget=1024, trace=None):
    problem = suite.get_problem_by_function_dimension_instance(f, d, instance)
    seed = d * 100000 + f * 100 + instance
    order = list(SOLVERS)
    random.Random(seed).shuffle(order)
    rows = []
    for solver in order:
        before = problem.evaluations
        trial = Trial(problem, 16 * d // 5 if scaled else budget)
        solve(solver, trial, d, seed)
        duration = time.perf_counter_ns() - trial.start
        if trace is not None:
            trace.extend(trial.values)
        if problem.evaluations - before != len(trial.values):
            raise RuntimeError("COCO and recorder disagree")
        rows.append(dict(d=d, f=f, instance=instance, seed=seed, solver=solver,
                         **trial.summary(duration)))
    if len({r["f0"] for r in rows}) != 1:
        raise RuntimeError("solvers disagree on the initial cost")
    return rows


def initialize(path):
    global suite, library
    # A worker runs one synchronous search and calls Python on every
    # evaluation. Keep the GIL across the native call in this worker.
    library = ctypes.PyDLL(path)
    library.legacy = not hasattr(library, "search_box")
    entry = library.search if library.legacy else library.search_box
    entry.argtypes = (ctypes.c_size_t, ctypes.c_size_t, CALLBACK if library.legacy else BOX_CALLBACK)
    entry.restype = ctypes.c_size_t
    suite = cocoex.Suite("bbob-largescale", "instances:1-15", "")
    run_case(20, 1, 15)  # Warm imports and native libraries outside reported trials.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--dimensions", type=int, nargs="+", choices=DIMS, default=DIMS)
    parser.add_argument("--functions", type=int, nargs="+", choices=range(1, 25),
                        default=range(1, 25))
    parser.add_argument("--instances", type=int, nargs="+", choices=range(1, 16),
                        default=range(11, 16))
    parser.add_argument("--scaled", action="store_true", help="Use 3.2 calls per dimension")
    args = parser.parse_args()
    cases = sorted(set(itertools.product(args.dimensions, args.functions, args.instances)),
                   reverse=True)
    for file in (*(SOURCE.parent / name for name in sources(SOURCE.parent)), HERE / "bridge.rs"):
        print(file.name, "SHA-256", hashlib.sha256(file.read_bytes()).hexdigest(), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = str(Path(tmp) / "learn.so")
        subprocess.run(["rustc", "--edition=2021", "--crate-type=cdylib", "-O",
                        str(HERE / "bridge.rs"), "-o", path], check=True)
        with args.out.open("x", newline="") as output, ProcessPoolExecutor(
            args.workers, initializer=initialize, initargs=(path,)
        ) as pool:
            futures = {pool.submit(run_case, *case, args.scaled): case for case in cases}
            for i, future in enumerate(as_completed(futures), 1):
                try:
                    rows = future.result()
                except Exception as error:
                    for pending in futures:
                        pending.cancel()
                    raise RuntimeError(f"failed at {futures[future]}") from error
                if i == 1:
                    writer = csv.DictWriter(output, fieldnames=list(rows[0]), lineterminator="\n")
                    writer.writeheader()
                writer.writerows(rows)
                output.flush()
                if i % 10 == 0 or i == len(cases):
                    print(f"{i}/{len(cases)} cases", flush=True)


if __name__ == "__main__":
    main()
