"""Affine counter updates and short-circuit trees over shared byte observations."""

from forest_inputs import temps


SIZES = (8, 9, 10, 11)
MAX = 2**64 - 1
COMPARISONS = {"<": "lt", ">": "gt", "<=": "le", ">=": "ge", "==": "eq", "!=": "ne"}


def fixture(count, limits, layers, guard, yes, no, posts):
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
    for d, (seed, cap, weight, bias) in enumerate(layers):
        lines.extend(indent + s for s in [
            f"let mut n{d} = {seed};", f"while n{d} > 0",
            f"    invariant n{d} <= {cap}", f"    decreases n{d} as int", "{",
            f"    n{d} = n{d} - 1;", f"    let k{d} = n{d};",
            f"    let w{d} = k{d} * {weight};", f"    let b{d} = h{d} + {bias};",
            f"    let h{d+1} = b{d} + w{d};"])
        loops.append(f"⟨{str(seed == 'j').lower()},{cap},{weight},{bias}⟩")
        indent += "    "

    depth = len(layers)
    bases = {"k": f"k{depth-1}", "h": f"h{depth}"}

    def expr(index):
        base, offset = index
        return f"{bases[base]} + {offset}"

    def index_term(index):
        base, offset = index
        return f"⟨{str(base == 'h').lower()},{offset}⟩"

    def load(root, index):
        return f"p{root}[{expr(index)}]", f"⟨{root},{index_term(index)}⟩"

    def predicate(tree):
        match tree:
            case ("!", child):
                source, term = predicate(child)
                return f"!({source})", f"(.neg {term})"
            case ("&&" | "||" as op, left, right):
                a, l = predicate(left)
                b, r = predicate(right)
                return f"({a}) {op} ({b})", f"(.join {str(op == '||').lower()} {l} {r})"
            case (str(op), left, right) if op in COMPARISONS:
                a, l = load(*left)
                b, r = load(*right)
                return f"{a} {op} {b}", f"(.cmp {l} {r} .{COMPARISONS[op]})"
            case _:
                raise ValueError(f"unexpected guard {tree!r}")

    def call(site):
        a, b, c = [f"p{r}[{expr(lo)}..{expr(hi)}]" for r, lo, hi in site]
        lines.extend(indent + "    " + s for s in [
            "match box_try_new(x) {", "    Some(z) => {",
            f"        put(&mut {a}, &{b}, &mut {c}, z);", "    }", "    None => {}", "}"])
        args = [f"⟨{r},{index_term(lo)},{index_term(hi)}⟩" for r, lo, hi in site]
        return "⟨" + ",".join(args) + "⟩"

    condition, tree = predicate(guard)
    lines.append(indent + f"if {condition} {{")
    first = call(yes)
    lines.append(indent + "} else {")
    second = call(no)
    lines.extend("    " * i + "}" for i in reversed(range(depth+2)))
    lines.extend(["", "fn main() {}", ""])
    shape = (f"⟨{list(sizes)}, {limits[0]}, {limits[1]}, [{','.join(loops)}], "
             f"{tree}, {first}, {second}, {posts}⟩")
    return "\n".join(lines).encode(), shape


def balanced(offset=2, end=2):
    a = ("<", (0, ("h", 1)), (1, ("k", 2)))
    b = (">", (0, ("k", 1)), (0, ("h", 1)))
    c = ("<", (2, ("k", 2)), (3, ("h", 1)))
    d = (">", (3, ("h", 2)), (3, ("h", offset)))
    tree = ("&&", ("!", ("||", a, b)), ("||", c, ("!", d)))
    yes = ((0, ("h", 1), ("h", end)), (1, ("k", 2), ("h", 4)), (2, ("h", 0), ("h", 1)))
    no = ((2, ("k", 1), ("h", 3)), (0, ("k", 1), ("k", 3)), (1, ("h", 2), ("h", 4)))
    return fixture(4, (2, 3), [("j", 3, 2, 1)], tree, yes, no, [])


def skipped(weight=3, end=4, post=9):
    a = (">", (2, ("h", 1)), (0, ("k", 1)))
    b = ("<", (2, ("k", 1)), (2, ("h", 1)))
    c = (">", (1, ("h", 2)), (0, ("h", 0)))
    tree = ("!", ("||", a, ("&&", b, c)))
    yes = ((1, ("h", 1), ("h", 2)), (2, ("h", 1), ("h", 3)), (0, ("k", 0), ("h", 2)))
    no = ((2, ("k", 1), ("h", end)), (0, ("k", 1), ("k", 3)), (1, ("h", 1), ("h", 2)))
    layers = [("i", 2, 2, 1), ("j", 2, weight, 0)]
    return fixture(3, (2, 2), layers, tree, yes, no, [(1, post)])


def empty(weight=MAX // 2, middle=0, bias=1):
    tree = ("<", (0, ("h", 1)), (0, ("h", 1)))
    yes = ((0, ("k", 0), ("k", 1)), (1, ("h", 1), ("h", 2)), (2, ("h", 0), ("h", 1)))
    no = ((2, ("k", 0), ("k", 1)), (0, ("k", 0), ("h", 1)), (1, ("h", 1), ("h", 2)))
    layers = [("i", 3, weight, 0), ("i", 3, middle, bias), ("j", 0, 4, 2)]
    return fixture(3, (3, 0), layers, tree, yes, no, [])


def repeated(root=0, mirror=None):
    same = ("<", (0, ("h", 1)), (root, ("h", 1)))
    if mirror is not None:
        swapped = (">", (root, ("h", 1)), (mirror, ("h", 1)))
        same = ("&&", same, ("!", swapped))
    rhs = (">", (2, ("k", 1)), (0, ("h", 8)))
    yes = ((0, ("k", 0), ("k", 1)), (1, ("h", 1), ("h", 9)), (2, ("h", 0), ("h", 1)))
    no = ((2, ("k", 0), ("k", 1)), (0, ("k", 0), ("h", 2)), (1, ("h", 1), ("h", 2)))
    return fixture(3, (2, 0), [("i", 2, 2, 0)], ("&&", same, rhs), yes, no, [])


def relations(order=">="):
    left, right = (0, ("h", 1)), (2, ("k", 1))
    both = ("&&", ("<=", left, right), (order, left, right))
    rhs = ("&&", ("!=", right, left), ("==", right, (0, ("h", 8))))
    yes = ((0, ("k", 0), ("k", 1)), (1, ("h", 1), ("h", 2)), (2, ("h", 0), ("h", 1)))
    no = ((2, ("k", 0), ("k", 1)), (0, ("k", 0), ("h", 2)), (1, ("h", 1), ("h", 2)))
    return fixture(3, (2, 0), [("i", 2, 2, 0)], ("&&", both, rhs), yes, no, [])


# Use the first iteration for loop controls and a zero-trip outer
# loop for the postcondition. Arithmetic probes stop at the failing
# operation, before its result binder is introduced.
BYTE = 128
BYTE_ROOTS = {"p2"}


def cut(d, seed):
    n = seed - 1
    return {f"x0_n{d}": seed, f"x1_n{d}": seed, f"x2_n{d}": n,
            f"x0_k{d}": n, **temps(2*d+1, n)}


# The two left comparisons give false. Negating their disjunction
# reaches the right subtree, whose first test is 128 < 0. The final
# comparison either misses p3 or reads p3[7] twice and selects put.
BALANCED_EDGE = {
    "x0_j": 3, **cut(0, 3), "x0_w0": 4, "x0_b0": 1, "x0_h1": 5,
    **temps(2, 6, 6, 0, 4, 4, 0), **temps(10, 3, 3, 0, 6, 6, 0),
    **temps(19, 4, 4, BYTE, 6, 6, 0), **temps(27, 7, 7, 0),
}
BALANCED_EDITS = (
    ("NestedLoad", *balanced(offset=6), [5, 6] + list(range(25, 57)),
     "main::fill#s42.bounds.1", {**BALANCED_EDGE, "t30_0": 11}, {}, (), ("t0_0", "t17_0")),
    ("ShortSlice", *balanced(end=1), [5, 6] + list(range(28, 42)),
     "main::fill#s61.precondition.1", {**BALANCED_EDGE, **temps(30, 7, 7, 0),
                                      **temps(36, 6, 6, 6, 6, 4, 9, 4, 9, 5, 6, 5, 6)},
     {}, ("cr50", "t35_0"), ("t0_0", "t17_0", "t34_0", "t26_1", "t26_2", "t18_0", "t18_2")),
)

# Skipping both comparisons in the right subtree leaves the negated
# result false. The two counters give h2 = 1 + 2*1 + 3*1 = 6.
SKIPPED_EDGE = {
    "x0_i": 2, "x0_j": 2, **cut(0, 2), "x0_w0": 2, "x0_b0": 1, "x0_h1": 3,
    **cut(1, 2), "x0_w1": 3, "x0_b1": 3, "x0_h2": 6, **temps(4, 7, 7, BYTE, 2, 2, 0),
}
SKIPPED_EDITS = (
    ("Wide", *skipped(end=5), [12, 13] + list(range(46, 60)), "main::fill#s64.bounds.2",
     {**SKIPPED_EDGE, **temps(42, 2, 11)}, {}, ("cr60", "t41_0"),
     ("t0_0", "t2_0", "t10_0", "t11_0", "t11_2")),
    ("Post", *skipped(post=8), [60], "main::fill#s72.postcondition.1", {}, {}, (), ()),
)

# The third countdown never enters. The first two produce MAX - 1
# and MAX. Check each of the three independent overflow obligations.
OUTER = {"x0_i": 3, **cut(0, 3)}
MIDDLE = {**OUTER, "x0_w0": MAX - 1, "x0_h1": MAX - 1, **cut(1, 3)}
EMPTY_EDITS = (
    ("Product", *empty(weight=MAX // 2 + 1), [5, 6] + list(range(8, 59)),
     "main::fill#s7.overflow.1", OUTER, {}, (), ("t0_0",)),
    ("Bias", *empty(bias=2), [12, 13] + list(range(16, 59)),
     "main::fill#s17.overflow.1", MIDDLE, {}, (), ("t0_0", "t2_0")),
    ("Sum", *empty(middle=1), [12, 13] + list(range(15, 59)),
     "main::fill#s18.overflow.1", {**MIDDLE, "x0_w1": 2, "x0_b1": MAX}, {}, (), ("t0_0", "t2_0")),
)

# A strict comparison of p0[h1+1] with itself makes both the invalid
# read and the bad slice unreachable. Replacing just the second root
# with p2 reaches the read at offset ten in an eight-byte array.
REPEATED_EDITS = (
    ("ChangedRoot", *repeated(2), [5, 6] + list(range(14, 49)), "main::fill#s22.bounds.1",
     {"x0_i": 2, **cut(0, 2), "x0_w0": 2, "x0_h1": 2,
      **temps(2, 3, 3, 0, 3, 3, BYTE), **temps(10, 2, 2, BYTE, 10)}, {}, (), ("t0_0", "t8_0")),
)

# The left test implies the reverse-ordered greater-than comparison.
# Changing the latter to compare p2 with itself reaches the bad read.
MIRROR_EDITS = (
    ("Operand", *repeated(2, 2), [5, 6] + list(range(18, 53)), "main::fill#s33.bounds.1",
     {"x0_i": 2, **cut(0, 2), "x0_w0": 2, "x0_h1": 2,
      **temps(2, 3, 3, 0, 3, 3, BYTE), **temps(10, 3, 3, BYTE, 3, 3, BYTE),
      **temps(19, 2, 2, BYTE, 10)}, {}, (), ("t0_0", "t8_0", "t17_0", "t9_0", "t9_2")),
)

# The two non-strict comparisons force equality. The reversed
# disequality therefore skips the final load. Replacing >= by <=
# reaches p0[10] when the two observed bytes are 0 and 128.
RELATION_EDITS = (
    ("Order", *relations("<="), [5, 6] + list(range(19, 57)), "main::fill#s40.bounds.1",
     {"x0_i": 2, **cut(0, 2), "x0_w0": 2, "x0_h1": 2,
      **temps(2, 3, 3, 0, 2, 2, BYTE), **temps(10, 3, 3, 0, 2, 2, BYTE),
      **temps(18, 2, 2, BYTE, 3, 3, 0), **temps(26, 2, 2, BYTE, 10)},
     {}, (), ("t0_0", "t8_0", "t16_0", "t9_0", "t9_2", "t24_0")),
)

CASES = (
    ("Balanced", balanced(), 56, "b6755d962d70af926728e015dcc14710e7fabd3323505edbe91558a808eaa4f4",
     BALANCED_EDITS),
    ("Skipped", skipped(), 60, "defc144a203972e2ec994dcf88492d2bef0dc48af1d48617b9940e8c598b404f",
     SKIPPED_EDITS),
    ("Empty", empty(), 58, "9ce753780c182982be8dc2e4b74b877335c0ec66ffa5bdf612df6c7022e2aa26",
     EMPTY_EDITS),
    ("Repeated", repeated(), 48, "2790d4f777380089adbc248fc0dc9d44323dfac23e2a0edaa4cf48e9a3d36f0e",
     REPEATED_EDITS),
    ("Mirror", repeated(2, 0), 52, "ba43cf528f5a36cfd6376d8f9b2955e8eba40ec4b1eb297ca74b769718b221f8",
     MIRROR_EDITS),
    ("Relations", relations(), 56, "9f6f33b19d7d2326380332223ce4ab789317cd990caabbe31e10ae85006c8f8c",
     RELATION_EDITS),
)
