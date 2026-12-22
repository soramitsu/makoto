"""Verify a learned terminal-state table and time the compiled graph functions."""
import argparse
from pathlib import Path
from random import Random
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
create = run_path(str(HERE / "fixture.py"))["create"]
reference = run_path(str(HERE.parent / "learn-custom-stop" / "benchmark.py"))
stream, helpers = reference["stream"], reference["helpers"]
Graph, U8, case = stream["Graph"], stream["U8"], stream["case"]
# 73 * (-7) = -511 = 1 modulo 256. Invert multiplication on the 16
# possible multiples of 17. This avoids evaluating the teacher expression.
STOPS = sorted((-7 * i) % 256 for i in range(0, 256, 17))
SHAPES = [(1, 1, 0), (1, 1, 1), (8, 12, 3), (8, 12, 257),
          (64, 4096, 8), (4096, 0, 2048), (4096, 4096, 512), (1, 1, 65537)]


def signal(total, steps):
    value = min(255, total)
    return b"" if value in STOPS else bytes([value]) * steps


def prepare(kamotsu, source, out):
    training, domain = create(source)
    graphs = stream["sequence"]["enumerate_domain"](domain)
    cases = [dict(**g, steps=n) for g in graphs for n in domain["steps"]]
    rows = sum(len(signal(sum(g["nodes"][u] for u, _ in g["edges"]), g["steps"]))
               for g in cases)
    if len(cases) != 352 or any(g in training for g in cases):
        raise ValueError("expected a disjoint proof domain")
    # The training set has every pooled byte. A rule that ignores one
    # terminal class or silently falls back to the table must fail here.
    rejected = out.with_name("symbolic-only")
    trial = subprocess.run([
        kamotsu, "--package", source, "learn", "--item", "flow::incoming", "--as", "flow::amounts",
        "--architecture", "gnn", "--hops", "1", "--hidden-width", "1",
        "--inputs", source / "inputs.json", "--output-length", "generalize", "--max-error", "0",
        "--prove-equivalent", source / "domain.json", "--out", rejected,
    ], capture_output=True, text=True)
    if (trial.returncode == 0 or rejected.exists()
            or "no graph model fits" not in trial.stdout + trial.stderr):
        raise ValueError(f"expected refusal of a table-only fit {trial.stdout} {trial.stderr}")
    fit, elapsed = helpers["learn"](
        kamotsu, source, out, "flow::incoming", "flow::amounts",
        "--architecture", "gnn", "--hops", "1", "--hidden-width", "1",
        "--inputs", source / "inputs.json", "--output-length", "function",
        "--max-error", "0", "--selection", "native",
        "--prove-equivalent", source / "domain.json")
    helpers["check_selection"](fit, "flow::incoming", "gnn", 0)
    model, check, proof = fit["model"], fit["validation"], fit["equivalence"]
    stops = [dict(index=0, row=[x], context=[x]) for x in STOPS]
    expected = dict(before_emit=True, limit="steps", index="usize",
                    tree={"default": False, "stops": stops})
    if (model["function"] != expected or model["output_length"] != "function"
            or model["pooling"] != "clipped-sum" or model["output_channels"] != 1
            or model["decoder"]["initial"] != [dict(weights=[1], bias=0)]
            or model["decoder"]["transition"] != [dict(weights=[0, 1, 0], bias=0)]):
        raise ValueError("expected the exact table and a repeating decoder")
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["empty_outputs"] != len(stops)
            or check["exact_coordinates"] != 2 * (len(training) - len(stops))):
        raise ValueError("training predictions differ from the modular-inverse oracle")
    if (fit["proof"]["assumptions"] or proof["status"] != "proved"
            or proof["method"] != "exhaustive-interpreter-v1" or proof["domain"] != domain
            or proof["inputs"] != len(cases) or proof["coordinates"] != rows
            or proof["output_rows"] != rows):
        raise ValueError("finite equivalence check differs from the expected domain")
    start = perf_counter_ns()
    subprocess.run([kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([kamotsu, "--package", out, "test", "--native"], check=True)
    return dict(fit=fit, symbolic_fit_refused=True, learn_command_ns=elapsed, equivalence_replay_ns=replay,
                finite_domain=dict(inputs=len(cases), unseen=len(cases), output_rows=rows))


def check_native(pair):
    # Every sender pair, both choices of destination and clipped sums.
    pairs = boundaries = 0
    for a in range(256):
        answers = [signal(a + b, 5) for b in range(256)]
        graphs = [case([a, b], [0, 1], [0, b % 2], 5, len(answer))
                  for b, answer in enumerate(answers)]
        pairs += reference["check_batch"](pair, graphs, answers)
    for n in [0, 1, 2, 3, 255, 256, 257]:
        answers = [signal(a, n) for a in range(256)]
        graphs = [case([a], [0], [0], n, len(answer)) for a, answer in enumerate(answers)]
        boundaries += reference["check_batch"](pair, graphs, answers)
    return dict(sender_pairs=pairs, boundary_checks=boundaries, fallback_checks=stream["fallback"](pair))


def workload(pair, trials, n, m, steps):
    # Mix immediate stops, near misses, and saturation. Concentrate repeated
    # edges on zero-valued sources to keep large graphs from always clipping.
    rng = Random(n * 173 + m)
    values = [0, 1, 6, 7, 8, 17, 18, 19, 72, 126, 127, 137, 191, 244, 245, 255]
    graphs, labels = [], []
    for i, v in enumerate(values):
        x = [0] * n
        if m >= 2:
            x[0], x[1] = v // 2, v - v // 2
            src = [0, 1] + [rng.randrange(2, n) for _ in range(m - 2)]
            if i == len(values) - 1:
                src[-1] = 1
        else:
            x[0] = v
            src = [0] * m
        dst = [rng.randrange(n) for _ in range(m)]
        answer = signal(sum(x[u] for u in src), steps)
        labels.append(answer)
        graphs.append(case(x, src, dst, steps, len(answer)))
    cases = (Graph * len(graphs))(*graphs)
    lengths = list(map(len, labels))
    repeats = max(1, (1 << 16) // (len(graphs) * (n + m) + sum(lengths)))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{n} vertices, {m} edges, limit {steps}"
    result = helpers["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                              [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, steps=steps,
                output_rows=sum(lengths), max_output_rows=max(lengths),
                empty_outputs=lengths.count(0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timed pairs")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        report = prepare(args.kamotsu, root / "teacher", root / "fitted")
        pair = stream["functions"](args.makotoc, root / "fitted")
        checks = check_native(pair)
        workloads = [workload(pair, args.trials, *shape) for shape in SHAPES]
    stream["stream"]["save"](args, stream["FLAGS"], report, workloads, **checks)


if __name__ == "__main__":
    main()
