"""Check learned tree deadlines on all byte pairs and benchmark unseen totals."""
import json
import shutil
import subprocess
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
common = run_path(str(HERE.parent / "learn-generalize-graph" / "generalize.py"))
tree = run_path(str(HERE.parent / "learn-stop-tree" / "benchmark.py"))
U8, SIZE, STACK, FLAGS = (tree[key] for key in ["U8", "SIZE", "STACK", "FLAGS"])
# Nodes, balanced shape, trees per batch, step limit, optional data pattern.
SHAPES = [(1, True, 32, 0), (1, True, 16, 131073), (31, True, 32, 1),
          (31, True, 32, 400), (2047, True, 12, 65537), (64, False, 32, 3),
          (2048, False, 12, 1538), (262144, False, 4, 65536),
          (16383, True, 8, 1600, "dense"), (131072, False, 4, 1600, "early")]


def context(row):
    # Sum in arbitrary precision without mirroring the recursive fold.
    pending = [row["tree"]]
    supply = demand = 0
    while pending:
        node = pending.pop()
        if node is not None:
            supply += node["supply"]
            demand += node["demand"]
            pending.extend([node["left"], node["right"]])
    return min(255, supply), min(255, demand)


def oracle(state, steps):
    x, y = state
    return bytes(state) * min(steps, 263 + 3 * x + 2 * y)


def check_batch(dll, states, limits, width=1, values=None):
    if values is None:
        values = b"".join(bytes(state) for state in states)
    if len(values) != 2 * width * len(states) or len(limits) != len(states):
        raise ValueError("tree inputs do not match the oracle batch size")
    answers = [oracle(state, limit) for state, limit in zip(states, limits)]
    expected = b"".join(answers)
    # The C bridge keeps independent expected lengths and input budgets.
    lengths = [len(answer) // 2 for answer in answers]
    counts = (SIZE * (2 * len(states)))(*lengths, *limits)
    forest = dll.make_trees((U8 * len(values)).from_buffer_copy(values), width, len(states), True)
    if not forest:
        raise MemoryError("could not allocate trees")
    try:
        for fn in [dll.reference, dll.fitted]:
            out = (U8 * len(expected))()
            fn(forest, width, len(states), counts, out, len(states))
            if bytes(out) != expected:
                raise ValueError(f"incorrect tree sequence on {fn.__name__}")
    finally:
        dll.release_trees(forest)
    return len(states)


def check_native(dll):
    checked = set()
    for x in range(256):
        states = [(x, y) for y in range(256)]
        check_batch(dll, states, [1600] * len(states))
        checked.update(states)
    states, limits = [], []
    for x in range(256):
        state = (x, 255 - x)
        stop = len(oracle(state, 1600)) // 2
        for limit in (stop - 1, stop, stop + 1):
            states.append(state)
            limits.append(limit)
    return checked, check_batch(dll, states, limits)


def check_partial_saturation(dll):
    # Only one channel reaches 255 before the right child. Its sibling
    # channel always needs the last byte, even when the root itself is full.
    checked = 0
    for full in [(255, 0, 1), (0, 255, 1), (128, 127, 1)]:
        for swap in [False, True]:
            states, values = [], bytearray()
            for total in range(1, 256):
                partial = (0, total - 1, 1)
                x, y = (partial, full) if swap else (full, partial)
                values.extend(x)
                values.extend(y)
                states.append((min(255, sum(x)), min(255, sum(y))))
            checked += check_batch(dll, states, [1600] * len(states), 3, values)
    return checked


def measure(dll, seen, trials, width, balanced, cases, limit, pattern="sparse"):
    rng = Random(width)
    values, expected, lengths, states = bytearray(), bytearray(), [], set()
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        if pattern == "dense":
            # Every leaf contributes. The left subtree alone clips both sums.
            supply[:] = bytes([7 + k]) * width
            demand[:] = bytes([19 - k]) * width
        elif pattern == "early":
            # Node two settles both totals in a chain with a long nonzero tail.
            supply[:] = bytes([2 + k]) * width
            demand[:] = bytes([5 + k]) * width
            supply[2] = demand[2] = 255
        elif k % 4 == 0:
            supply[-1], demand[-1] = 1, 1
        elif k % 4 == 1:
            supply[-1], demand[-1] = 253, 7
        elif k % 4 == 2:
            supply[0], demand[0] = 150, 99
            supply[-1], demand[-1] = 255, 255
        else:
            for j in rng.sample(range(width), min(8, width)):
                supply[j], demand[j] = 2 * rng.randrange(20), 2 * rng.randrange(12)
            supply[-1] += 1
            demand[-1] += 1
        values.extend(supply)
        values.extend(demand)
        state = min(255, sum(supply)), min(255, sum(demand))
        states.add(state)
        answer = oracle(state, limit)
        expected.extend(answer)
        lengths.append(len(answer) // 2)
    if states & seen:
        raise ValueError("a timed tree has a training context")
    forest = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not forest:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{'balanced' if balanced else 'zigzag'} depth {depth}, limit {limit}"
    if pattern != "sparse":
        label = f"{pattern} {label}"
    try:
        repeats = max(1, (1 << 16) // (cases * width + sum(lengths)))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        inputs = (forest, width, cases, tree["limits"](lengths, limit))
        status = dll.small_stack_check(*inputs, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        timing = common["helpers"]["timed"](
            label, cases * repeats, [dll.reference, dll.fitted], inputs, [answers, answers], trials)
        return dict(timing, depth=depth, nodes_per_tree=width, trees=cases, steps=limit,
                    pattern=pattern,
                    contexts=sorted(states), output_rows=sum(lengths), max_output_rows=max(lengths),
                    empty_outputs=lengths.count(0), checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def isolate_fold(args, fitted, report):
    """Compare the two folds with the same generated decoder and allocation schedule."""
    source = fitted.parent / "traversals"
    source.mkdir()
    shutil.copy(fitted / "Kamotsu.toml", source)
    shutil.copytree(fitted / "src", source / "src")
    path = source / "src/tree.mkt"
    body = path.read_text()
    prefix, original = body.split("pub fn labels(")
    _, candidate = original.split("pub fn both(")
    decoder, _ = candidate.split("fn learnfold(")
    if decoder.count("learnfold(") != 1 or "return 65535u64" not in candidate:
        raise ValueError("expected the fitted saturating fold")
    baseline = decoder.replace("learnfold(", "totals(")
    path.write_text(prefix + "pub fn labels(" + baseline + "pub fn both(" + candidate)

    # This is a new program. Verify and replay it independently.
    out = fitted.parent / "compared"
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", source, "learn", "--compare",
                    "--item", "tree::labels", "--as", "tree::both",
                    "--prove-equivalent", HERE / "domain.json", "--out", out], check=True)
    elapsed = perf_counter_ns() - start
    comparison = json.loads((out / "learn.json").read_text())
    proof = comparison["equivalence"]
    if (comparison["selection"] != "comparison" or comparison["proof"]["assumptions"]
            or proof["status"] != "proved" or proof["method"] != "exhaustive-interpreter-v1"
            or proof["domain"] != json.loads((HERE / "domain.json").read_text())
            or any(proof[k] != report["finite_domain"][k]
                   for k in ["inputs", "output_rows", "coordinates"])):
        raise ValueError("expected a fresh finite proof for the two traversals")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    report.update(comparison=comparison, compare_command_ns=elapsed,
                  comparison_replay_ns=replay, reference="full fold with fitted decoder")
    return out


def main():
    args = common["options"](__doc__, tree=True)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        seen, report = common["prepare"](args, HERE, out, tree["sequence"]["enumerate_domain"],
                                         context, oracle)
        if args.isolate_fold:
            out = isolate_fold(args, out, report)
        dll = tree["compile_library"](args.makotoc, out)
        states, boundaries = check_native(dll)
        checked = common["coverage"](states, report)
        partial = check_partial_saturation(dll)
        workloads = [measure(dll, seen, args.trials, *shape) for shape in SHAPES]
    common["save"](args, FLAGS, report, workloads, native_contexts=checked,
                   leaves=len(states), boundary_checks=boundaries,
                   partial_saturation_checks=partial, small_stack=dict(depth=262144, stack_bytes=STACK))


if __name__ == "__main__":
    main()
