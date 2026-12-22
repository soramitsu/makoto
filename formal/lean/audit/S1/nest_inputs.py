"""Nested countdowns with prefix sums, two byte reads and mixed slice calls."""

from forest_inputs import temps


SIZES = (8, 9, 10, 11, 12, 13)
MAX = 2**64 - 1


def fixture(count, limits, layers, left, op, right, yes, no, posts, *, extra=None):
    sizes = SIZES[:count]
    args = ", ".join(f"p{r}: &mut [u8; {n}]" for r, n in enumerate(sizes))
    lines = ["fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)",
             "    requires a.len() > 0", "    requires b.len() > 0",
             "    requires c.len() > 0", "{", "    a[0] = b[0];", "    c[0] = *z;", "}", "",
             f"fn fill({args}, i: usize, x: u8, j: usize)", "    uses alloc",
             f"    requires i <= {limits[0]}", f"    requires j <= {limits[1]}"]
    lines.extend(f"    ensures p{r}.len() == {n}" for r, n in posts)
    lines.extend(["{", "    let h0: usize = 0;"])

    indent = "    "
    loops = []
    for level, (src, cap) in enumerate(layers):
        counter = f"n{level}"
        lines.extend(indent + s for s in [
            f"let mut {counter} = {src};", f"while {counter} > 0",
            f"    invariant {counter} <= {cap}", f"    decreases {counter} as int", "{",
            f"    {counter} = {counter} - 1;", f"    let h{level+1} = h{level} + {counter};"])
        loops.append(f"⟨{str(src == 'j').lower()},{cap}⟩")
        indent += "    "

    depth = len(layers)
    bases = {"n": f"n{depth-1}", "h": f"h{depth}"}

    def expr(index):
        base, offset = index
        return f"{bases[base]} + {offset}"

    def index_term(index):
        base, offset = index
        return f"⟨{str(base == 'h').lower()},{offset}⟩"

    def load(root, index):
        return f"p{root}[{expr(index)}]"

    def load_term(root, index):
        return f"⟨{root},{index_term(index)}⟩"

    def call(site):
        a, b, c = [f"p{r}[{expr(lo)}..{expr(hi)}]" for r, lo, hi in site]
        lines.extend(indent + "    " + s for s in [
            "match box_try_new(x) {", "    Some(z) => {",
            f"        put(&mut {a}, &{b}, &mut {c}, z);", "    }", "    None => {}", "}"])
        args = [f"⟨{r},{index_term(lo)},{index_term(hi)}⟩" for r, lo, hi in site]
        return "⟨" + ",".join(args) + "⟩"

    guard = f"{load(*left)} {op} {load(*right)}"
    tail = "none"
    if extra is not None:
        join, a, cmp, b = extra
        guard += f" {join} {load(*a)} {cmp} {load(*b)}"
        tail = (f"some ⟨{str(join == '||').lower()}, {load_term(*a)}, {load_term(*b)}, "
                f"{str(cmp == '>').lower()}⟩")
    lines.append(indent + f"if {guard} {{")
    first = call(yes)
    lines.append(indent + "} else {")
    second = call(no)
    lines.extend("    " * i + "}" for i in reversed(range(depth+2)))
    lines.extend(["", "fn main() {}", ""])
    shape = (f"⟨{list(sizes)}, {limits[0]}, {limits[1]}, [{','.join(loops)}], "
             f"{load_term(*left)}, {load_term(*right)}, {str(op == '>').lower()}, "
             f"{first}, {second}, {posts}, {tail}⟩")
    return "\n".join(lines).encode(), shape


def read(middle=2, offset=1, end=6):
    yes = ((0, ("h", 0), ("n", end)), (1, ("n", 1), ("h", 3)), (2, ("h", 1), ("h", 2)))
    no = ((3, ("n", 1), ("h", 4)), (2, ("h", 0), ("n", 7)), (0, ("n", 0), ("h", 3)))
    layers = [("i", 3), ("j", middle), ("i", 3)]
    return fixture(4, (3, 2), layers, (0, ("h", offset)), "<", (2, ("n", 2)), yes, no, [(2, 10)])


def deep(offset=3, start=1, base="n", last=12):
    yes = ((4, ("h", 0), ("n", 6)), (1, ("n", 2), ("h", 3)), (0, ("n", 0), ("h", 2)))
    no = ((3, ("n", start), ("h", 2)), (5, ("h", 1), (base, 8)), (4, ("h", 1), ("h", 6)))
    layers = [("j", 3), ("i", 2), ("j", 3), ("i", 2)]
    return fixture(6, (2, 1), layers, (1, ("n", 4)), ">", (5, ("h", offset)), yes, no,
                   [(1, 9), (4, last)])


def single(offset=1, end=4):
    yes = ((0, ("h", 1), ("n", 2)), (1, ("n", 3), ("h", end)), (2, ("h", 0), ("n", 1)))
    no = ((2, ("n", 2), ("h", 3)), (0, ("n", 1), ("n", 3)), (1, ("h", 2), ("n", 4)))
    return fixture(3, (2, 2), [("j", 3)], (2, ("n", offset)), ">", (1, ("h", 1)), yes, no, [])


def stopped(middle=2):
    yes = ((0, ("h", 0), ("n", 1)), (1, ("n", 1), ("h", 2)), (2, ("n", 0), ("n", 1)))
    no = ((2, ("n", 0), ("n", 1)), (0, ("n", 0), ("h", 1)), (1, ("h", 1), ("h", 2)))
    layers = [("i", MAX), ("i", middle), ("j", 0)]
    return fixture(3, (2, 0), layers, (0, ("h", 1)), "<", (2, ("n", 1)), yes, no, [(0, 8)])


def conj(offset=1, end=3):
    yes = ((0, ("h", 1), ("n", 2)), (1, ("n", 3), ("h", 4)), (2, ("h", 0), ("n", 1)))
    no = ((2, ("n", 2), ("h", end)), (0, ("n", 1), ("n", 3)), (1, ("h", 2), ("n", 4)))
    rhs = ("&&", (3, ("n", 2)), ">", (1, ("h", offset)))
    return fixture(4, (2, 3), [("j", 3)], (0, ("n", 1)), "<", (2, ("h", 1)), yes, no, [],
                   extra=rhs)


def disj(end=3):
    yes = ((0, ("h", 0), ("n", end)), (3, ("n", 1), ("h", 2)), (2, ("h", 1), ("h", 2)))
    no = ((3, ("n", 0), ("h", 1)), (2, ("h", 1), ("n", 3)), (1, ("n", 1), ("n", 2)))
    rhs = ("||", (0, ("n", 2)), "<", (3, ("h", 3)))
    return fixture(4, (2, 2), [("i", 2), ("j", 2)], (2, ("h", 2)), ">", (1, ("n", 1)),
                   yes, no, [], extra=rhs)


def point(seeds, i, j, *counters):
    """Values at the loop cuts, after subtraction and after each prefix sum."""
    values = {"x0_i": i, "x0_j": j}
    total = 0
    for level, (src, n) in enumerate(zip(seeds, counters, strict=True)):
        total += n
        values.update({f"x0_n{level}": i if src == "i" else j, f"x1_n{level}": n + 1,
                       f"t{2*level+1}_0": n, f"x2_n{level}": n, f"x0_h{level+1}": total})
    return values


def flags(depth):
    return tuple(f"t{2*i}_0" for i in range(depth))


# The guard reads two distinct mutable roots. At the initial iteration
# 0 < 128 selects the true arm and the edited first slice is [5..5].
BYTE = 128
BYTE_ROOTS = {"p2", "p5"}
READ_EDGE = point("iji", 3, 2, 2, 1, 2)
READ_EDITS = (
    ("Middle", *read(middle=1), [5, 6] + list(range(9, 53)), "main::fill#s8.invariant_entry.1",
     {**point("i", 3, 2, 2), "x0_n1": 2}, {}, (), flags(1)),
    ("Guard", *read(offset=3), [15, 16] + list(range(19, 53)), "main::fill#s20.bounds.1",
     {**READ_EDGE, "t6_0": 8}, {}, (), flags(3)),
    ("Empty", *read(end=3), [15, 16] + list(range(24, 38)), "main::fill#s38.precondition.1",
     {**READ_EDGE, **temps(6, 6, 6, 0, 4, 4, BYTE), **temps(14, 5, 5, 5, 5, 3, 8, 3, 8, 6, 7, 6, 7)},
     {}, ("cr27", "t13_0"), flags(3) + ("t12_0",)),
)

# The first and third cuts can be at their caps despite the smaller
# bound on j at entry to those loops. The guard reads
# shared p1 and p5, so 0 > 128 is false. Changing only the upper base
# of the shared argument from n3 to h4 raises the endpoint from 9 to 14.
DEEP_EDGE = point("jiji", 2, 1, 2, 1, 2, 1)
DEEP_FALSE = {**DEEP_EDGE, **temps(8, 5, 5, 0, 9, 9, BYTE)}
DEEP_EDITS = (
    ("Right", *deep(offset=7), [20, 21] + list(range(26, 58)), "main::fill#s29.bounds.1",
     {**DEEP_EDGE, **temps(8, 5, 5, 0, 13)}, {}, (), flags(4)),
    ("Reversed", *deep(start=8), [20, 21] + list(range(43, 58)), "main::fill#s49.bounds.1",
     {**DEEP_FALSE, **temps(29, 9, 8)}, {}, ("cr45", "t28_0"), flags(4)),
    ("Oversize", *deep(base="h"), [20, 21] + list(range(48, 58)), "main::fill#s52.bounds.2",
     {**DEEP_FALSE, **temps(29, 2, 8, 2, 8, 7, 14)}, {}, ("cr45", "t28_0"), flags(4)),
    ("BadPost", *deep(last=13), [59], "main::fill#s57.postcondition.2", {}, {}, (), ()),
)

# With one layer the final sum and counter agree. The first offset
# overflows at n0 = 1 and fits at n0 = 0, where the index is too large.
SINGLE_EDITS = (
    ("Overflow", *single(offset=MAX), [5, 6] + list(range(9, 43)),
     ("main::fill#s7.overflow.1", "main::fill#s8.bounds.1"),
     (point("j", 0, 2, 1), {**point("j", 0, 1, 0), "t2_0": MAX}), {}, (), flags(1)),
    ("Short", *single(end=3), [5, 6] + list(range(18, 28)), "main::fill#s26.precondition.2",
     {**point("j", 0, 2, 1), **temps(2, 2, 2, BYTE, 2, 2, 0),
      **temps(10, 2, 3, 2, 3, 4, 4, 4, 4, 1, 2, 1, 2)},
     {}, ("cr15", "t9_0"), flags(1) + ("t8_0",)),
)

# The third loop never runs. The second sum must still fit a usize.
# Increasing the middle cap permits (MAX - 1) + 2 before that loop.
STOPPED_EDITS = (
    ("Prefix", *stopped(middle=3), [5, 6] + list(range(9, 53)), "main::fill#s12.overflow.1",
     {**point("i", 2, 0, MAX - 1), "x0_n1": 2, "x1_n1": 3, "t3_0": 2, "x2_n1": 2},
     {}, (), flags(2)),
)

# For &&, 0 < 128 forces both right-hand loads. The changed index 9
# misses p1. With valid loads, 0 > 0 is false and the else call runs.
CONJ_LEFT = {**point("j", 0, 3, 2), **temps(2, 3, 3, 0, 3, 3, BYTE)}
CONJ_EDITS = (
    ("Checked", *conj(offset=7), [5, 6] + list(range(15, 47)), "main::fill#s19.bounds.1",
     {**CONJ_LEFT, **temps(10, 4, 4, 0, 9)}, {}, (), flags(1) + ("t8_0",)),
    ("Equal", *conj(end=9), [5, 6] + list(range(33, 47)), "main::fill#s41.bounds.2",
     {**CONJ_LEFT, **temps(10, 4, 4, 0, 3, 3, 0), **temps(31, 4, 11)}, {},
     ("cr37", "t30_0"), flags(1) + ("t8_0",)),
)

# For ||, 128 > 0 skips the other loads. The joined true result still
# requires the first call to respect the length of p0.
DISJ_EDITS = (
    ("Skipped", *disj(end=8), [10, 11] + list(range(23, 37)), "main::fill#s35.bounds.2",
     {**point("ij", 2, 2, 1, 1), **temps(4, 4, 4, BYTE, 2, 2, 0), **temps(20, 2, 9)},
     {}, ("cr31", "t19_0"), flags(2) + ("t10_0", "t11_0", "t11_2")),
)

CASES = (
    ("Read", read(), 53, "9e8a7200742b1305f581ced876d4f65eb29a882cf5b02e98d095bc4edc6200b4",
     READ_EDITS),
    ("Deep", deep(), 59, "9bc802ce9325a688a31de54fc90f6d79616c16c94f8d1be61504fdf2bcf4c32b",
     DEEP_EDITS),
    ("Single", single(), 42, "26687dfa41ed49f8cbe73164614e39d556676bf97a5579d694830469b040b205",
     SINGLE_EDITS),
    ("Stopped", stopped(), 53, "4546684bfae0f1efb4e8bd590007dc9a6168c9916bce5a66de22a2a7ad94e659",
     STOPPED_EDITS),
    ("Conj", conj(), 46, "342cbdb23f2b3b11cf7e4e68131852947c21f0a2011a2e58db0d8c643d2e44df",
     CONJ_EDITS),
    ("Disj", disj(), 51, "c9c07c2fc236b7f934d46be690d35186e02b48f2f046f937bda6b69e4e94ecc6",
     DISJ_EDITS),
)
