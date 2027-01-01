"""ctypes utilities for the separate boosted, tree-budget and ordered studies."""

import ctypes as c
from random import Random
from statistics import median
from time import perf_counter_ns

U8 = c.c_uint8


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
