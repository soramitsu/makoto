"""Learn a stopping function from two tree totals and check on a 64 KiB stack."""
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
function = run_path(str(HERE.parent / "learn-function-graph" / "function.py"))
# The earlier stop example has the same private tree and vector layouts,
# including separate arrays for budgets and expected result lengths.
tree = run_path(str(HERE.parent / "learn-stop-tree" / "benchmark.py"))
U8, STACK, FLAGS, SHAPES = (tree[key] for key in ["U8", "STACK", "FLAGS", "SHAPES"])


def count(row):
    pending = [row["tree"]]
    supply = demand = 0
    while pending:
        node = pending.pop()
        if node is not None:
            supply += node["supply"]
            demand += node["demand"]
            pending.extend([node["left"], node["right"]])
    return len(result(supply, demand, row["steps"])) // 2


def result(supply, demand, limit):
    # Each input channel contributes its own deadline. Choose the earlier
    # before building the answer directly, without decoding one row at a time.
    x, y = min(255, supply), min(255, demand)
    copies = min(limit, 257 + x, 300 + y) if x else 0
    return bytes([x, y]) * copies


def check_leaves(dll):
    for s in range(256):
        values = bytearray(b"".join(bytes([s, d]) for d in range(256)))
        answers = [result(s, d, 520) for d in range(256)]
        expected = b"".join(answers)
        counts = tree["limits"]([len(row) // 2 for row in answers], 520)
        forest = dll.make_trees((U8 * len(values)).from_buffer(values), 1, 256, True)
        if not forest:
            raise MemoryError("could not allocate leaves")
        try:
            for fn in [dll.reference, dll.fitted]:
                out = (U8 * len(expected))()
                fn(forest, 1, 256, counts, out, 256)
                if bytes(out) != expected:
                    raise ValueError(f"incorrect result for supply {s} on {fn.__name__}")
        finally:
            dll.release_trees(forest)
    return 256 * 256


def measure(dll, trials, width, balanced, cases, limit):
    rng = Random(width)
    values, expected, lengths = bytearray(), bytearray(), []
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        if k % 4 == 0:
            demand[-1] = 47
        elif k % 4 == 1:
            # The deepest node controls the earlier deadline at position 307.
            supply[-1], demand[-1] = 253, 7
        elif k % 4 == 2:
            supply[0], supply[-1] = 150, 255
            demand[-1] = 255
        else:
            for j in rng.sample(range(width), min(3, width)):
                supply[j], demand[j] = rng.randrange(5), rng.randrange(3)
        values.extend(supply)
        values.extend(demand)
        answer = result(sum(supply), sum(demand), limit)
        expected.extend(answer)
        lengths.append(len(answer) // 2)

    forest = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not forest:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{'balanced' if balanced else 'zigzag'} depth {depth}, limit {limit}"
    try:
        repeats = max(1, (1 << 16) // (cases * width + sum(lengths)))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        inputs = (forest, width, cases, tree["limits"](lengths, limit))
        status = dll.small_stack_check(*inputs, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        timing = function["helpers"]["timed"](
            label, cases * repeats, [dll.reference, dll.fitted], inputs, [answers, answers], trials)
        return dict(timing, depth=depth, nodes_per_tree=width, trees=cases, steps=limit,
                    output_rows=sum(lengths), max_output_rows=max(lengths),
                    empty_outputs=lengths.count(0), checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def main():
    args = function["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = function["prepare"](args, HERE, out, "tree::labels", "tree::both",
                                     2, tree["sequence"]["enumerate_domain"], count)
        dll = tree["compile_library"](args.makotoc, out)
        leaves = check_leaves(dll)
        workloads = [measure(dll, args.trials, *shape) for shape in SHAPES]
    function["save"](args, FLAGS, report, workloads, leaves=leaves,
                     small_stack=dict(depth=262144, stack_bytes=STACK))


if __name__ == "__main__":
    main()
