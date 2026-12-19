"""Verify and time eight hops on graphs with two node and two edge channels."""
import argparse
import json
import platform
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
harness = run_path(str(HERE.parent / "learn-features" / "benchmark.py"))
Graph, U8 = harness["Graph"], harness["U8"]


def workload(pair, trials, n):
    rng = Random(221 + n)
    graphs, labels = [], []
    for i in range(32):
        # Start with a directed cycle in random vertex order. Add a
        # parallel edge, a self-loop or a chord in place of the first edge.
        vertices = list(range(n))
        rng.shuffle(vertices)
        root = vertices[0]
        edges = list(zip(vertices, vertices[1:] + [root]))
        if i % 4:
            edges[0] = [edges[-1], (root, root), (vertices[n // 2], root)][i % 4 - 1]
        rng.shuffle(edges)
        src, dst = zip(*edges)
        base = [rng.randrange(165) for _ in vertices]
        extra = [rng.randrange(70) for _ in vertices]
        gain = [rng.randrange(24) for _ in edges]
        loss = [rng.randrange(48) for _ in edges]
        args = (base, extra, src, dst, gain, loss, root)
        graphs.append(harness["case"](*args))
        labels.append(harness["oracle"](*args, rounds=8))
    if len(set(labels)) < 8:
        raise ValueError("expected varied outputs on eight-hop feature graphs")
    cases = (Graph * len(graphs))(*graphs)
    repeats = max(1, 1024 // n)
    expected = (U8 * (len(labels) * repeats))(*(labels * repeats))
    result = harness["timed"](f"8 layers, 4 features, {n} nodes", len(expected), pair,
                              (cases, len(cases)), [expected, expected], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--trials", type=int, default=16)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    with TemporaryDirectory() as temp:
        out = Path(temp) / "learned"
        fit, elapsed, _ = harness["fit_graph"](args, HERE, out, "relays", 8, 48, 7, 5)
        pair = harness["functions"](args.makotoc, out, prefix="makoto_6relays_6relays")
        invalid = harness["fallback_checks"](pair)
        workloads = [workload(pair, args.trials, n) for n in (9, 64, 65, 256, 4096)]
        if args.report:
            report = dict(host=platform.platform(), learn_command_ns=elapsed, fit=fit,
                          fallback_checks=invalid, workloads=workloads)
            args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
