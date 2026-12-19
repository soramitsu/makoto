"""Benchmark vector hidden states and independently check selection and predictions."""
import argparse
import json
import platform
import subprocess
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
harness = run_path(str(HERE.parent / "learn-features" / "benchmark.py"))
Graph, U8 = harness["Graph"], harness["U8"]


def oracle(supply, demand, src, dst, delivery, request, root):
    # Gather just the incoming edges at the root and its senders. Byte
    # saturation commutes with addition of further nonnegative terms.
    def total(readings, offsets):
        incoming = [0] * len(readings)
        for u, v, delta in zip(src, dst, offsets):
            incoming[v] += readings[u] + delta
        return min(255, sum(incoming[u] + delta
                            for u, v, delta in zip(src, dst, offsets) if v == root))

    return max(0, total(supply, delivery) - total(demand, request))


def workload(pair, trials, n, m):
    rng = Random(7000 + n + m)
    rows, labels = [], []
    for i in range(32):
        root, middle, leaf = rng.sample(range(n), 3)
        senders = [v for v in range(n) if v != root]
        edges = [(middle, root), (leaf, middle)]
        if i % 4 == 1:
            edges.append((middle, root))
        elif i % 4 == 2:
            edges.append((root, root))
        elif i % 4 == 3:
            edges.append((root, leaf))
        edges.extend((rng.randrange(n), rng.choice(senders)) for _ in range(m - len(edges)))
        rng.shuffle(edges)
        src, dst = zip(*edges)
        scale = (17, 54, 129, 256)[i // 8]
        supply = [rng.randrange(scale) for _ in range(n)]
        demand = [rng.randrange(scale) for _ in range(n)]
        delivery = [rng.randrange(25) for _ in edges]
        request = [rng.randrange(25) for _ in edges]
        args = (supply, demand, src, dst, delivery, request, root)
        rows.append(harness["case"](*args))
        labels.append(oracle(*args))
    if len(set(labels)) < 4 or 0 not in labels:
        raise ValueError("insufficient variation in expected balances")
    cases = (Graph * len(rows))(*rows)
    answers = labels * max(1, 8192 // m)
    expected = (U8 * len(answers))(*answers)
    result = harness["timed"](f"{n} nodes, {m} edges", len(answers), pair,
                              (cases, len(cases)), [expected, expected], trials)
    return dict(result, graphs=len(rows), nodes=n, edges=m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    item, target = "balance::signal", "balance::preview"
    flags = ["--architecture", "gnn", "--inputs", HERE / "graphs.json",
             "--max-error", "0", "--hops", "2", "--selection", "native"]
    with TemporaryDirectory() as temp:
        out, narrow = Path(temp) / "vector", Path(temp) / "scalar"
        scalar = subprocess.run(
            [args.kamotsu, "--package", HERE, "learn", "--item", item, "--as", target,
             *flags, "--hidden-width", "1", "--out", narrow], capture_output=True, text=True)
        if scalar.returncode != 1 or "K0603" not in scalar.stdout + scalar.stderr or narrow.exists():
            raise ValueError("the scalar model should fail the zero-error budget")
        fit, elapsed = harness["learn"](args.kamotsu, HERE, out, item, target, *flags,
                                       "--hidden-width", "auto")
        harness["helpers"]["check_selection"](fit, item, "gnn", 0)
        model = fit["model"]
        ranks = {t["rank"]: t["hidden_width"] for t in model["trials"] if t["rank"] is not None}
        timings = {}
        for attempt in fit["attempts"]:
            if attempt["accepted"]:
                width = ranks[attempt["ranks"][0]]
                timings.setdefault(width, {})[attempt["optimization"] or "standard"] = (
                    attempt["native"]["candidate_ns"])
        if set(timings) != {2, 3, 4} or any(set(v) != {"standard", "small-graph-gather"}
                                             for v in timings.values()):
            raise ValueError("expected two verified implementations at each width")
        if (fit["validation"]["exact"] != 48 or model["hops"] != 2
                or model["readout"]["weights"][:2] != [1, -1]
                or fit["proof"]["assumptions"] != 0):
            raise ValueError("unexpected balance model")
        lines = subprocess.check_output([args.kamotsu, "--message-format", "json",
                                         "--package", out, "test", "--native"], text=True)
        cases = [r for r in map(json.loads, lines.splitlines()) if r["kind"] == "example"]
        actual = {r["name"] for r in cases if r.get("stated_outcome_matches") is True}
        native = {r["name"] for r in cases if r["mode"] == "native" and r["passed"] and not r["skipped"]}
        if len(actual & native) != 5 or len(native) != 7:
            raise ValueError("a native example or stated prediction differed")
        pair = harness["functions"](args.makotoc, out, prefix="makoto_7balance_7balance")
        invalid = harness["fallback_checks"](pair)
        workloads = [workload(pair, args.trials, n, m) for n, m in
                     [(8, 12), (8, 16), (8, 17), (64, 128), (65, 128), (256, 512), (4096, 4096)]]
        if args.report:
            report = dict(host=platform.platform(), learn_command_ns=elapsed, fit=fit,
                          candidate_ns_by_width=timings, fallback_checks=invalid, workloads=workloads)
            args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
