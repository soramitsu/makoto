"""Fit a graph countdown, verify the proof and time the native functions."""
import ctypes as c
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sequence = run_path(str(HERE / "sequence.py"))
# Reuse the checked byte-vector ABI, C batch driver and randomized paired timer.
bridge = run_path(str(HERE.parent / "learn-length-graph" / "benchmark.py"))
case, Graph, U8 = bridge["case"], bridge["Graph"], bridge["U8"]
SHAPES = [(1, 0), (1, 1), (8, 12), (64, 128), (64, 4096), (4096, 0), (4096, 4096)]


def oracle(row):
    # All messages are nonnegative. Clipping once after the full sum gives
    # the same length as clipping at receivers and then pooling.
    total = sum(row["nodes"][u] for u, _ in row["edges"])
    return bytes(range(min(255, total), 0, -1))


def enumerate_domain(domain):
    for n in range(1, domain["max_nodes"] + 1):
        endpoints = list(product(range(n), repeat=2))
        for x in product(domain["values"], repeat=n):
            for m in range(domain["max_edges"] + 1):
                for edges in product(endpoints, repeat=m):
                    yield dict(nodes=list(x), edges=list(map(list, edges)))


def check_pairs(pair):
    # Cover all pairs of byte-valued senders. Alternate between the same
    # destination and two destinations to exercise both saturation paths.
    for a in range(256):
        cases = (Graph * 256)(*(case([a, b], [0, 1], [0, b % 2], min(255, a + b))
                                for b in range(256)))
        expected = b"".join(bytes(range(min(255, a + b), 0, -1)) for b in range(256))
        for fn in pair:
            out = (U8 * len(expected))()
            fn(cases, len(cases), out, len(cases))
            if bytes(out) != expected:
                raise ValueError(f"incorrect sender-pair countdown for {a} on {fn.__name__}")
    # A fused implementation must still reject a late invalid destination
    # after the pooled sum has already saturated.
    bad = (Graph * 1)(case([255], [0, 0], [0, 1], 0))
    for fn in pair:
        fn(bad, 1, (U8 * 1)(), 1)
    return 256 * 256


def workload(pair, trials, n=None, m=None):
    mixed = n is None
    rng = Random(1729 if mixed else n * 173 + m)
    graphs, labels = [], []
    for i in range(32):
        nodes, edges = SHAPES[i % len(SHAPES)] if mixed else (n, m)
        src = [rng.randrange(nodes) for _ in range(edges)]
        dst = [rng.randrange(nodes) for _ in range(edges)]
        if edges >= 4:
            src[:4], dst[:4] = [0, 0, 1, 1], [1, 1, 0, 1]
        # Mix zero lengths, full lengths, small counts and unsaturated sums.
        mode = i % 4
        if mode == 0:
            x = [0] * nodes
        elif mode == 1:
            x = [rng.randrange(256) for _ in range(nodes)]
            if src:
                x[src[0]] = 255
        elif mode == 2:
            x = [0] * nodes
            if src:
                x[src[-1]] = rng.randrange(1, 4)
        else:
            x = [rng.randrange(max(2, 255 // max(1, edges))) for _ in range(nodes)]
        answer = oracle(dict(nodes=x, edges=zip(src, dst)))
        labels.append(answer)
        graphs.append(case(x, src, dst, len(answer)))
    cases = (Graph * len(graphs))(*graphs)
    repeats = 1 if mixed else max(1, 8192 // (n + m + max(map(len, labels))))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = "mixed lengths" if mixed else f"{n} nodes, {m} edges"
    result = bridge["harness"]["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                                        [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, output_rows=sum(map(len, labels)),
                max_output_rows=max(map(len, labels)), empty_outputs=labels.count(b""))


def main():
    args = sequence["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = sequence["prepare"](args, HERE, out, "flow::incoming", "flow::amounts",
                                     1, enumerate_domain, oracle)
        pair = bridge["functions"](args.makotoc, out)
        inputs = check_pairs(pair)
        invalid = bridge["fallback"](pair) + 1
        workloads = [workload(pair, args.trials, *shape) for shape in [*SHAPES, ()]]
    sequence["save"](args, bridge["FLAGS"], report, workloads, sender_pairs=inputs,
                     fallback_checks=invalid)


if __name__ == "__main__":
    main()
