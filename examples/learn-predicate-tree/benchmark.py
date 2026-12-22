"""Compare learned or supplied tree predicates and check on a 64 KiB stack."""
import shutil
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
predicate = run_path(str(HERE.parent / "learn-predicate-graph" / "predicate.py"))
# The earlier stop example has the same private tree and vector layouts,
# including separate arrays for budgets and expected result lengths.
tree = run_path(str(HERE.parent / "learn-stop-tree" / "benchmark.py"))
U8, STACK, FLAGS, SHAPES = (tree[key] for key in ["U8", "STACK", "FLAGS", "SHAPES"])


def supplied_variant(root):
    # Keep the initial reserve, decoder and all test data unchanged.
    root.mkdir()
    for filename in ["Kamotsu.toml", "domain.json", "inputs.json"]:
        shutil.copy(HERE / filename, root)
    shutil.copytree(HERE / "src", root / "src")
    path = root / "src" / "tree.mkt"
    source = path.read_text()
    helper = """fn finished(a: u8, b: u8, x: u8, y: u8, k: usize) -> bool {
    if 9u8 <= b { true } else { a <= 2u8 }
}

"""
    inline = """let halt = if 9u8 <= b { true } else { a <= 2u8 };
        if halt {"""
    call = """let haltflag = finished(a, b, have, want, k);
        if haltflag {"""
    if source.count(inline) != 1 or source.count("pub fn labels(") != 1:
        raise ValueError("expected one inline stop guard in tree::labels")
    source = source.replace("pub fn labels(", helper + "pub fn labels(")
    path.write_text(source.replace(inline, call))
    return root


def count(row):
    pending = [row["tree"]]
    supply = demand = 0
    while pending:
        node = pending.pop()
        if node is not None:
            supply += node["supply"]
            demand += node["demand"]
            pending.extend([node["left"], node["right"]])
    return max(0, min(row["steps"], min(255, supply) - 2, 9 - min(255, demand)))


def result(supply, demand, limit):
    # Compute distances to each stopping boundary and take the smaller.
    a, b = min(255, supply), min(255, demand)
    n = max(0, min(limit, a - 2, 9 - b))
    answer = bytearray(n * 2)
    answer[::2] = bytes(range(a, a - n, -1))
    answer[1::2] = bytes(range(b, b + n))
    return answer


def check_leaves(dll):
    for s in range(256):
        values = bytearray(b"".join(bytes([s, d]) for d in range(256)))
        answers = [result(s, d, 257) for d in range(256)]
        expected = b"".join(answers)
        counts = tree["limits"]([len(row) // 2 for row in answers], 257)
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
            # The deepest node controls a demand-driven stop after two rows.
            supply[-1], demand[-1] = 253, 7
        elif k % 4 == 2:
            supply[0], supply[-1] = 150, 255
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
        timing = predicate["helpers"]["timed"](label, cases * repeats, [dll.reference, dll.fitted],
                                          inputs, [answers, answers], trials)
        return dict(timing, depth=depth, nodes_per_tree=width, trees=cases, steps=limit,
                    output_rows=sum(lengths), max_output_rows=max(lengths),
                    empty_outputs=lengths.count(0), checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def main():
    args = predicate["options"](__doc__, function="tree::finished")
    with TemporaryDirectory() as tmp:
        source = supplied_variant(Path(tmp) / "source") if args.stop_predicate else HERE
        out = Path(tmp) / "fitted"
        report = predicate["prepare"](args, source, out, "tree::labels", "tree::both",
                                      2, tree["sequence"]["enumerate_domain"], count)
        dll = tree["compile_library"](args.makotoc, out)
        leaves = check_leaves(dll)
        workloads = [measure(dll, args.trials, *shape) for shape in SHAPES]
    predicate["save"](args, FLAGS, report, workloads, leaves=leaves,
                 small_stack=dict(depth=262144, stack_bytes=STACK))


if __name__ == "__main__":
    main()
