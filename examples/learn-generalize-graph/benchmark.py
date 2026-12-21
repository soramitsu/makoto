"""Test a learned periodic stop on every graph context and time unseen totals."""
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
common = run_path(str(HERE / "generalize.py"))
bridge = run_path(str(HERE.parent / "learn-custom-stop" / "benchmark.py"))
stream = bridge["stream"]
Graph, case, U8 = (bridge[key] for key in ["Graph", "case", "U8"])
# Vertices, edges, step limit.
SHAPES = [(1, 1, 0), (8, 12, 1), (8, 12, 257), (8, 12, 768),
          (64, 4096, 512), (4096, 0, 1025), (4096, 4096, 65536), (1, 1, 131073)]


def context(row):
    # All contributions are nonnegative, so one clip suffices.
    return (min(255, sum(row["nodes"][u] for u, _ in row["edges"])),)


def oracle(state, steps):
    value, = state
    if value in range(3, 256, 7):
        return b""
    return bytes(state) * min(steps, 257 + 2 * value)


def check_native(pair):
    states = set()
    for a in range(256):
        graphs, answers = [], []
        for b in range(256):
            state = (min(255, a + b),)
            states.add(state)
            answer = oracle(state, 768)
            graphs.append(case([a, b], [0, 1], [0, b % 2], 768, len(answer)))
            answers.append(answer)
        bridge["check_batch"](pair, graphs, answers)

    graphs, answers = [], []
    for state in sorted(states):
        stop = len(oracle(state, 768))
        for limit in (stop - 1, stop, stop + 1) if stop else (0, 1, 257):
            expected = oracle(state, limit)
            graphs.append(case(list(state), [0], [0], limit, len(expected)))
            answers.append(expected)
    return states, bridge["check_batch"](pair, graphs, answers)


def workload(pair, seen, trials, n, m, limit):
    rng = Random(n * 173 + m)
    graphs, labels, states = [], [], set()
    for i in range(16):
        # Source zero occurs once. Give it an odd value and the other
        # senders even values, or choose 254 for the longest nonempty run.
        src = ([0] + [rng.randrange(1, n) for _ in range(m - 1)]) if m else []
        dst = [rng.randrange(n) for _ in range(m)]
        if m >= 4:
            src[1:4], dst[1:4] = [1, 1, 2], [1, 1, 0]
        x = [0] * n
        if i % 4 == 0:
            x[0] = 17
        elif i % 4 == 1:
            x[0] = 254
        else:
            if i % 4 == 2:
                x = [2 * rng.randrange(20) for _ in range(n)]
            x[0] = rng.randrange(1, 256, 2)
        state = (min(255, sum(x[u] for u in src)),)
        states.add(state)
        expected = oracle(state, limit)
        labels.append(expected)
        graphs.append(case(x, src, dst, limit, len(expected)))
    if states & seen:
        raise ValueError("a timed graph has a training context")
    cases = (Graph * len(graphs))(*graphs)
    lengths = list(map(len, labels))
    repeats = max(1, (1 << 16) // (len(graphs) * (n + m) + sum(lengths)))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{n} vertices, {m} edges, limit {limit}"
    result = common["helpers"]["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                                        [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, steps=limit,
                contexts=sorted(states), output_rows=sum(lengths), max_output_rows=max(lengths),
                empty_outputs=lengths.count(0))


def main():
    args = common["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        seen, report = common["prepare"](args, HERE, out, stream["sequence"]["enumerate_domain"],
                                          context, oracle)
        pair = stream["functions"](args.makotoc, out)
        states, boundaries = check_native(pair)
        checked = common["coverage"](states, report)
        invalid = stream["fallback"](pair)
        workloads = [workload(pair, seen, args.trials, *shape) for shape in SHAPES]
    common["save"](args, stream["FLAGS"], report, workloads, native_contexts=checked,
                   sender_pairs=65536, boundary_checks=boundaries, fallback_checks=invalid)


if __name__ == "__main__":
    main()
