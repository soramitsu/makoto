"""Fit a tree sequence model, replay its proof and time native decoding."""
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sequence = run_path(str(HERE.parent / "learn-sequence-graph" / "sequence.py"))
# Both tree examples use the same private node layout and pair-vector ABI.
bridge = run_path(str(HERE.parent / "learn-length-tree" / "benchmark.py"))
U8, SIZE, STACK = bridge["U8"], bridge["SIZE"], bridge["STACK"]
SHAPES = [(1, True, 32), *bridge["SHAPES"]]


def countdown(supply, demand):
    count = min(255, supply)
    result = bytearray(2 * count)
    result[0::2] = bytes(range(count, 0, -1))
    result[1::2] = bytes(min(255, demand + i) for i in range(count))
    return result


def oracle(row):
    # Add in unbounded arithmetic before clipping, regardless of tree order.
    pending = [row]
    supply = demand = 0
    while pending:
        node = pending.pop()
        if node is not None:
            supply += node["supply"]
            demand += node["demand"]
            pending.extend([node["left"], node["right"]])
    return countdown(supply, demand)


def enumerate_domain(domain):
    by_size = [[None]]
    for n in range(1, domain["max_nodes"] + 1):
        trees = [dict(supply=s, demand=d, left=left, right=right)
                 for s, d in product(domain["values"], repeat=2)
                 for i in range(n) for left in by_size[i] for right in by_size[n - 1 - i]]
        by_size.append(trees)
        yield from trees


def check_leaves(dll):
    # One leaf for every possible initial context, including all 256 lengths
    # and all transitions to saturation. Check each returned vector length.
    for s in range(256):
        values = bytearray(b"".join(bytes([s, d]) for d in range(256)))
        expected = b"".join(countdown(s, d) for d in range(256))
        forest = dll.make_trees((U8 * len(values)).from_buffer(values), 1, 256, True)
        if not forest:
            raise MemoryError("could not allocate leaves")
        try:
            for fn in [dll.reference, dll.fitted]:
                out = (U8 * len(expected))()
                fn(forest, 1, 256, (SIZE * 256)(*([s] * 256)), out, 256)
                if bytes(out) != expected:
                    raise ValueError(f"incorrect leaf sequence for supply {s} on {fn.__name__}")
        finally:
            dll.release_trees(forest)
    return 256 * 256


def measure(dll, trials, width, balanced, cases):
    rng = Random(width)
    values, expected, lengths = bytearray(), bytearray(), []
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        if k % 4 == 0:
            demand[-1] = 47  # zero-length result
        elif k % 4 == 1:
            # The deepest leaf can drive emission even with a zero root.
            supply[-1], demand[-1] = 7, 253
        elif k % 4 == 2:
            supply[0], supply[-1] = 150, 255
            demand[-1] = 11
        else:
            for j in rng.sample(range(width), min(48, width)):
                supply[j], demand[j] = rng.randrange(8), rng.randrange(12)
        values.extend(supply)
        values.extend(demand)
        answer = countdown(sum(supply), sum(demand))
        expected.extend(answer)
        lengths.append(len(answer) // 2)

    forest = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not forest:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{'balanced' if balanced else 'zigzag'} depth {depth}"
    try:
        repeats = max(1, (1 << 16) // (width * cases + sum(lengths)))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        inputs = (forest, width, cases, (SIZE * cases)(*lengths))
        status = dll.small_stack_check(*inputs, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        result = bridge["harness"]["timed"](label, cases * repeats, [dll.reference, dll.fitted],
                                            inputs, [answers, answers], trials)
        return dict(result, depth=depth, nodes_per_tree=width, trees=cases,
                    output_rows=sum(lengths), max_output_rows=max(lengths),
                    empty_outputs=lengths.count(0), checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def main():
    args = sequence["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = sequence["prepare"](args, HERE, out, "tree::labels", "tree::both",
                                     2, enumerate_domain, oracle)
        dll = bridge["compile_library"](args.makotoc, out)
        leaves = check_leaves(dll)
        workloads = [measure(dll, args.trials, *shape) for shape in SHAPES]
    sequence["save"](args, bridge["FLAGS"], report, workloads, leaves=leaves,
                     small_stack=dict(depth=262144, stack_bytes=STACK))


if __name__ == "__main__":
    main()
