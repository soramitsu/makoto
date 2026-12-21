"""Learn a graph decoder with a custom Makoto predicate and verify full-width indices."""
import argparse
import ctypes as c
import json
import subprocess
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
stream = run_path(str(HERE.parent / "learn-stream-graph" / "benchmark.py"))
helpers = stream["stream"]["helpers"]
case, Graph, U8 = (stream[key] for key in ["case", "Graph", "U8"])
# Vertices, edges and the maximum number of emitted bytes.
SHAPES = [(1, 1, 0), (8, 12, 1), (8, 12, 257), (8, 12, 513),
          (64, 4096, 512), (4096, 0, 1025), (4096, 4096, 65536), (1, 1, 131073)]


def signal(total, limit):
    # Independent closed form. No recurrence or low-byte index arithmetic.
    context = min(255, total)
    count = min(limit, context + 257) if context else 0
    return bytes([context]) * count


def length(row):
    return len(signal(sum(row["nodes"][u] for u, _ in row["edges"]), row["steps"]))


def prepare(args, out):
    domain = json.loads((HERE / "domain.json").read_text())
    training = json.loads((HERE / "inputs.json").read_text())
    lengths = list(map(length, training))
    covered = [dict(**row, steps=steps)
               for row in stream["sequence"]["enumerate_domain"](domain)
               for steps in domain["steps"]]
    rows = sum(map(length, covered))
    unseen = sum(row not in training for row in covered)
    fit, elapsed = helpers["learn"](
        args.kamotsu, HERE, out, "flow::incoming", "flow::amounts",
        "--architecture", "gnn", "--hops", "1", "--hidden-width", "1",
        "--inputs", HERE / "inputs.json", "--output-length", "predicate",
        "--stop-predicate", "flow::halt", "--max-error", "0", "--selection", "native",
        "--prove-equivalent", "all" if args.all_inputs else HERE / "domain.json")
    helpers["check_selection"](fit, "flow::incoming", "gnn", 0)
    model, check, proof = fit["model"], fit["validation"], fit["equivalence"]
    predicate = dict(before_emit=True, limit="steps", function="flow::halt", index="usize")
    if (model["output_length"] != "predicate" or model["pooling"] != "clipped-sum"
            or model["predicate"] != predicate or model["output_channels"] != 1
            or model["decoder"]["initial"] != [dict(weights=[1], bias=0)]
            or model["decoder"]["transition"] != [dict(weights=[0, 1, 0], bias=0)]):
        raise ValueError("unexpected custom predicate or transition")
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["exact_coordinates"] != sum(lengths)
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError("unexpected fit or proof")
    if args.all_inputs:
        if (proof["domain"] != "all" or proof["method"] != "core-identity-v1"
                or proof["teacher_digest"] != proof["candidate_digest"]
                or proof["canonical_bytes"] <= 0):
            raise ValueError("expected executable Core identity including the predicate")
    elif (proof["method"] != "exhaustive-interpreter-v1" or proof["inputs"] != len(covered)
          or proof["output_rows"] != rows or proof["coordinates"] != rows
          or proof["domain"] != domain):
        raise ValueError("unexpected finite-domain comparison")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return dict(fit=fit, learn_command_ns=elapsed, equivalence_replay_ns=replay,
                finite_domain=dict(inputs=len(covered), unseen=unseen, output_rows=rows))


def check_batch(pair, graphs, answers):
    cases = (Graph * len(graphs))(*graphs)
    expected = b"".join(answers)
    for fn in pair:
        out = (U8 * len(expected))()
        fn(cases, len(cases), out, len(cases))
        if bytes(out) != expected:
            raise ValueError(f"wrong repeated signal on {fn.__name__}")
    return len(graphs)


def check_pairs(pair):
    n = 0
    for a in range(256):
        answers = [signal(a + b, 520) for b in range(256)]
        graphs = [case([a, b], [0, 1], [0, b % 2], 520, len(answer))
                  for b, answer in enumerate(answers)]
        n += check_batch(pair, graphs, answers)
    return n


def check_boundaries(pair):
    # Test just before, at and past every positive stopping index. In
    # particular, position 258 must be distinguishable from position 2.
    graphs, answers = [], []
    for value in range(256):
        for limit in [value + 256, value + 257, value + 258]:
            expected = signal(value, limit)
            graphs.append(case([value], [0], [0], limit, len(expected)))
            answers.append(expected)
    return check_batch(pair, graphs, answers)


def workload(pair, trials, n, m, limit):
    rng = Random(n * 173 + m)
    graphs, labels = [], []
    for i in range(16):
        src = [rng.randrange(n) for _ in range(m)]
        dst = [rng.randrange(n) for _ in range(m)]
        if m >= 4:
            src[:4], dst[:4] = [0, 0, 1, 1], [1, 1, 0, 1]
        x = [rng.randrange([1, 256, 2, 12][i % 4]) for _ in range(n)]
        if src and i % 4 == 1:
            x[src[0]] = 255
        expected = signal(sum(x[u] for u in src), limit)
        labels.append(expected)
        graphs.append(case(x, src, dst, limit, len(expected)))
    cases = (Graph * len(graphs))(*graphs)
    lengths = list(map(len, labels))
    repeats = max(1, (1 << 16) // (len(graphs) * (n + m) + sum(lengths)))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{n} vertices, {m} edges, limit {limit}"
    result = helpers["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                              [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, steps=limit,
                output_rows=sum(lengths), max_output_rows=max(lengths),
                empty_outputs=lengths.count(0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--all-inputs", action="store_true",
                        help="require executable Core identity for every input")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = prepare(args, out)
        pair = stream["functions"](args.makotoc, out)
        inputs, boundaries = check_pairs(pair), check_boundaries(pair)
        invalid = stream["fallback"](pair)
        workloads = [workload(pair, args.trials, *shape) for shape in SHAPES]
    stream["stream"]["save"](args, stream["FLAGS"], report, workloads, sender_pairs=inputs,
                             boundary_checks=boundaries, fallback_checks=invalid)


if __name__ == "__main__":
    main()
