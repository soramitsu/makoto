"""ctypes utilities for the separate probes, boosted, tree-budget and ordered studies."""

import ctypes as c
from pathlib import Path
from random import Random
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
FUNCTIONS = [("exposure", "band", 0), ("contrast", "distance", 0),
             ("meter", "score", 0), ("calibration", "corrected", 1)]
U8, U16 = c.c_uint8, c.c_uint16


def compile_library(makotoc, package):
    source = subprocess.check_output([makotoc, "emit-c", "--library", "--release", package])
    darwin = sys.platform == "darwin"
    lib = package.parent / ("photometry.dylib" if darwin else "photometry.so")
    subprocess.run(
        ["clang", "-std=c11", "-O3", "-fPIC", "-dynamiclib" if darwin else "-shared",
         "-x", "c", "-", "-o", lib],
        input=source + b"\n" + (HERE / "bench.c").read_bytes(), check=True,
    )
    return c.CDLL(str(lib))


def calibrated(x):
    offset = [10, 11, 10, 9, 9, 10, 11, 10]
    return 2 * x + offset[x // 32]


def timed(title, count, functions, inputs, expected, trials):
    outputs = [type(array)() for array in expected]
    args = [(*inputs, out, count) for out in outputs]
    answers = [bytes(array) for array in expected]
    # Randomize which side runs first, with an equal number of each order.
    order = [0, 1] * (trials // 2)
    Random(41).shuffle(order)
    pairs = []
    for first in [0, 1, 0, 1] + order:
        elapsed = [0, 0]
        for side in (first, 1 - first):
            fn, call = functions[side], args[side]
            start = perf_counter_ns()
            fn(*call)
            elapsed[side] = perf_counter_ns() - start
            if bytes(outputs[side]) != answers[side]:
                raise ValueError(f"{title} returned incorrect results on side {side}")
        pairs.append(elapsed)
    pairs = pairs[4:]
    ratios = [a / b for a, b in pairs]
    baseline, fitted = (median(times) / count for times in zip(*pairs))
    wins = sum(r > 1 for r in ratios)
    print(f"{title:29} {baseline:7.3f} → {fitted:7.3f} ns/item   "
          f"{median(ratios):5.2f}×   {wins}/{trials} wins")
    return dict(name=title, items=count, exact_ns_per_item=baseline, learned_ns_per_item=fitted,
                median_paired_speedup=median(ratios), learned_wins=wins,
                first_side=order, paired_batch_ns=pairs)
