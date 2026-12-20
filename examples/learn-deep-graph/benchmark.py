"""Check and time eight rounds of message passing against an independent walk count."""
import argparse
import json
import platform
import subprocess
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
harness = run_path(str(HERE.parent / "learn-graph" / "benchmark.py"))
Graph, U8 = harness["Graph"], harness["U8"]


def oracle(nodes, edges, root):
    # Work backwards from the target, keeping exact counts of walks
    # instead of sending the sensor readings along the edges.
    count = [0] * len(nodes)
    count[root] = 1
    total = 0
    for length in range(1, 9):
        previous = [0] * len(nodes)
        for u, v in edges:
            previous[u] += count[v]
        count = previous
        if length >= 7:
            total += sum(x * n for x, n in zip(nodes, count))
    return min(255, total)


def workload(pair, trials, n):
    rng = Random(354 + n)
    graphs, labels = [], []
    for i in range(32):
        vertices = list(range(n))
        rng.shuffle(vertices)
        root = vertices[0]
        # Permuted rings ensure the eighth predecessor always exists.
        # Also cover parallel edges, branching and a disconnected root.
        edges = list(zip(vertices, vertices[1:] + vertices[:1]))
        if i % 4 == 1:
            edges.append(edges[-1])
        elif i % 4 == 2:
            edges.extend((rng.randrange(n), rng.randrange(n)) for _ in range(n // 2))
        elif i % 4 == 3:
            edges.pop()
        rng.shuffle(edges)
        edges = edges[:4096]
        nodes = [rng.randrange(160) for _ in vertices]
        src, dst = zip(*edges)
        graphs.append(harness["case"](nodes, src, dst, root))
        labels.append(oracle(nodes, edges, root))
    cases = (Graph * len(graphs))(*graphs)
    repeats = max(1, 1024 // n)
    expected = (U8 * (len(labels) * repeats))(*(labels * repeats))
    result = harness["timed"](f"8 layers, {n} nodes", len(expected), pair,
                              (cases, len(cases)), [expected, expected], trials)
    return dict(result, graphs=len(graphs), nodes=n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    item, target = "walks::signal", "walks::preview"
    flags = ["--architecture", "gnn", "--inputs", HERE / "graphs.json",
             "--max-error", "0", "--selection", "native"]
    with TemporaryDirectory() as temp:
        short, out = Path(temp) / "seven", Path(temp) / "eight"
        run = subprocess.run([args.kamotsu, "--package", HERE, "learn", "--item", item,
                              "--as", target, *flags, "--hops", "7", "--out", short],
                             capture_output=True, text=True)
        if run.returncode != 1 or "K0603" not in run.stdout + run.stderr or short.exists():
            raise ValueError("expected the seven-hop fit to fail the zero-error budget")
        report = measure(args, out, item, target, flags, 1)
        # Use a separate directory so the loader cannot reuse the first
        # compiled library when benchmarking the other representation.
        vector = Path(temp) / "vector"
        vector.mkdir()
        report["two_channels"] = measure(args, vector / "eight", item, target, flags, 2)
        if args.report:
            args.report.write_text(json.dumps(report, indent=2) + "\n")


def measure(args, out, item, target, flags, width):
    print(f"Timing eight layers with hidden width {width}.")
    fit, elapsed = harness["learn"](args.kamotsu, HERE, out, item, target,
                                    *flags, "--hops", "8", "--hidden-width", str(width))
    if fit["model"]["hops"] != 8 or fit["validation"]["exact"] != 24:
        raise ValueError("expected an eight-layer fit matching all 24 graphs")
    if width == 2:
        model = fit["model"]
        if (model["readout"]["weights"] != [1, 1] or
                not all(layer["own"][1][0] == 1 for layer in model["layers"])):
            raise ValueError("expected a second channel storing the previous reading")
    harness["helpers"]["check_selection"](fit, item, "gnn", 0)
    # Admitted contract values alone need not equal the actual answers.
    lines = subprocess.check_output([args.kamotsu, "--message-format", "json",
                                     "--package", out, "test", "--native"], text=True)
    reports = [x for x in map(json.loads, lines.splitlines()) if x["kind"] == "example"]
    matched = {x["name"] for x in reports if x.get("stated_outcome_matches") is True}
    native = {x["name"] for x in reports if x["mode"] == "native" and x["passed"] and not x["skipped"]}
    if len(matched & native) != 5 or len(native) != 7:
        raise ValueError("expected all seven native examples with five exact outputs")
    pair = harness["functions"](args.makotoc, out, prefix="makoto_5walks_5walks")
    harness["fallback_checks"](pair)
    workloads = [workload(pair, args.trials, n) for n in (9, 64, 65, 256, 4096)]
    return dict(host=platform.platform(), learn_command_ns=elapsed, fit=fit,
                workloads=workloads)


if __name__ == "__main__":
    main()
