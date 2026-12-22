"""Learn a graph stop predicate and time native rollouts."""
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
predicate = run_path(str(HERE / "predicate.py"))
# This entry has the same signature and independent expected-length field
# as the graph stream. Reuse its private C bridge and malformed inputs.
stream = run_path(str(HERE.parent / "learn-stream-graph" / "benchmark.py"))
case, Graph, U8 = (stream[key] for key in ["case", "Graph", "U8"])
# Vertices, edges and maximum steps per graph.
SHAPES = [(1, 1, 0), (8, 12, 1), (8, 12, 4), (8, 12, 257), (64, 4096, 31),
          (4096, 0, 257), (4096, 4096, 65536), (1, 1, 131073)]


def countdown(total, limit):
    # Choose the highest reachable marker directly. Below three, the
    # decoder eventually reaches zero and stays there until the cap.
    initial = min(255, total)
    if initial < 3:
        return (bytes(range(initial, 0, -1)) + bytes(limit))[:limit]
    marker = 7 if initial >= 7 else 3
    return bytes(range(initial, marker, -1))[:limit]


def count(row):
    total = sum(row["nodes"][u] for u, _ in row["edges"])
    return len(countdown(total, row["steps"]))


def check_pairs(pair):
    for a in range(256):
        answers = [countdown(a + b, 257) for b in range(256)]
        cases = (Graph * 256)(*(case([a, b], [0, 1], [0, b % 2], 257, len(answer))
                                for b, answer in enumerate(answers)))
        expected = b"".join(answers)
        for fn in pair:
            out = (U8 * len(expected))()
            fn(cases, len(cases), out, len(cases))
            if bytes(out) != expected:
                raise ValueError(f"incorrect countdown for sender {a} on {fn.__name__}")
    return 256 * 256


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
        answer = countdown(sum(x[u] for u in src), limit)
        labels.append(answer)
        graphs.append(case(x, src, dst, limit, len(answer)))
    cases = (Graph * len(graphs))(*graphs)
    lengths = list(map(len, labels))
    repeats = max(1, (1 << 16) // (len(graphs) * (n + m) + sum(lengths)))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{n} vertices, {m} edges, limit {limit}"
    result = predicate["helpers"]["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                                     [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, steps=limit,
                output_rows=sum(lengths), max_output_rows=max(lengths),
                empty_outputs=lengths.count(0))


def main():
    args = predicate["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = predicate["prepare"](args, HERE, out, "flow::incoming", "flow::amounts",
                                 1, stream["sequence"]["enumerate_domain"], count)
        pair = stream["functions"](args.makotoc, out)
        inputs, invalid = check_pairs(pair), stream["fallback"](pair)
        workloads = [workload(pair, args.trials, *shape) for shape in SHAPES]
    predicate["save"](args, stream["FLAGS"], report, workloads, sender_pairs=inputs,
                 fallback_checks=invalid)


if __name__ == "__main__":
    main()
