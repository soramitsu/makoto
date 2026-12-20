"""Mixed box and computed slice calls in guarded, repeated and recursive code."""


def fixture(kind, sizes, body, *, limit=3, invariant=3, posts=None):
    index = {"Straight": "i", "Loop": "n", "Recur": "j"}[kind]
    args = ", ".join(f"p{r}: &mut [u8; {n}]" for r, n in enumerate(sizes))
    lines = ["fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)",
             "    requires a.len() > 0", "    requires b.len() > 0",
             "    requires c.len() > 0", "{", "    a[0] = b[0];", "    c[0] = *z;", "}", "",
             f"fn fill({args}, i: usize, x: u8)", "    uses alloc", f"    requires i <= {limit}"]
    if posts is None:
        posts = [(len(sizes) - 1, sizes[-1])]
    lines.extend(f"    ensures p{root}.len() == {n}" for root, n in posts)
    if kind == "Straight":
        lines.append("{")
    elif kind == "Loop":
        lines.extend(["{", "    let mut n = i;", "    while n > 0",
                      f"        invariant n <= {invariant}", "        decreases n as int",
                      "    {", "        n = n - 1;"])
    else:
        lines.extend(["    decreases i as int", "{", "    if i > 0 {", "        let j = i - 1;"])

    def span(r, lo, hi):
        return f"p{r}[{index} + {lo}..{index} + {hi}]"

    def emit(code, indent):
        steps = []
        for first, second, third in code:
            if isinstance(first, int):
                lines.append(indent + f"if {index} < {first} {{")
                yes = emit(second, indent + "    ")
                lines.append(indent + "} else {")
                no = emit(third, indent + "    ")
                lines.append(indent + "}")
                steps.append(f".branch {first} {yes} {no}")
            else:
                call = f"put(&mut {span(*first)}, &{span(*second)}, &mut {span(*third)}, z);"
                lines.extend(indent + s for s in [
                    "match box_try_new(x) {", "    Some(z) => {", "        " + call,
                    "    }", "    None => {}", "}"])
                slices = ",".join(f"⟨{r},{lo},{hi}⟩" for r, lo, hi in (first, second, third))
                steps.append(f".call ⟨{slices}⟩")
        rest = ".done"
        for step in reversed(steps):
            rest = f"({step} {rest})"
        return rest

    code = emit(body, "    " if kind == "Straight" else "        ")
    if kind == "Recur":
        roots = ", ".join(f"&mut p{r}" for r in range(len(sizes)))
        lines.append(f"        fill({roots}, j, x);")
    if kind != "Straight":
        lines.append("    }")
    lines.extend(["}", "", "fn main() {}", ""])
    form = f".{kind.lower()} {limit}" + (f" {invariant}" if kind == "Loop" else "")
    return "\n".join(lines).encode(), f"⟨{list(sizes)}, {form}, {code}, {posts}⟩"


A = ((0, 1, 4), (1, 0, 2), (2, 2, 5))
B = ((3, 1, 3), (0, 0, 2), (1, 2, 3))
C = ((2, 2, 3), (3, 0, 2), (0, 0, 1))
D = ((1, 0, 1), (2, 1, 2), (3, 1, 2))
E = ((4, 2, 4), (1, 2, 3), (0, 0, 1))
F = ((5, 0, 5), (0, 0, 2), (4, 2, 4))

STRAIGHT = ((3, ((1, (A,), (B,)),), (C,)), D)
LOOP = ((1, (A,), (B,)), E)
RECUR = ((2, (F,), (B,)), C)

SIZES = (4, 5, 6, 5, 6, 7, 8)


def edit(kind, label, roots, body, changes, failed, values, grants, flags):
    src, shape = fixture(kind, SIZES[:roots], body)
    return label, src, shape, changes, "main::fill#" + failed, values, {}, grants, flags


def temps(start, *values):
    return {f"t{start+i}_0": v for i, v in enumerate(values)}


# At i = 1, the inner alternative passes a zero-width shared slice.
EMPTY = B[0], (0, 0, 0), B[2]
TAIL = D[0], D[1], (3, 1, 3)
STRAIGHT_EDITS = (
    edit("Straight", "Empty", 4, ((3, ((1, (A,), (EMPTY,)),), (C,)), D),
         list(range(24, 34)) + list(range(49, 65)), "s27.precondition.2",
         {"x0_i": 1, **temps(16, 2, 4, 2, 4, 1, 1, 1, 1, 3, 4, 3, 4)},
         ("cr16", "t15_0"), ("t0_0",)),
    edit("Straight", "Tail", 4, (STRAIGHT[0], TAIL), list(range(58, 65)), "s50.bounds.2",
         {"x0_i": 3, **temps(42, 3, 4, 3, 4, 4, 5, 4, 5, 4, 6)}, ("cr40", "t41_0"), ()),
)

# The two loop probes use different branches of the decremented counter.
OVERSIZE = (4, 2, 5), E[1], E[2]
REVERSED = (0, 5, 4), A[1], A[2]
LOOP_EDITS = (
    edit("Loop", "Oversize", 5, (LOOP[0], OVERSIZE), [5, 6] + list(range(39, 53)), "s35.bounds.2",
         {"x1_n": 3, "t1_0": 2, "x2_n": 2, **temps(30, 4, 7)}, ("cr31", "t29_0"), ("t0_0",)),
    edit("Loop", "Reversed", 5, ((1, (REVERSED,), (B,)), E),
         [5, 6] + list(range(8, 23)) + list(range(38, 53)), "s11.bounds.1",
         {"x1_n": 1, **temps(4, 5, 4)}, ("cr7", "t3_0"), ("t0_0", "t2_0")),
)

# The offset itself is a valid usize. Its sum with j is not.
OVERFLOW = (3, 1, 2**64 - 1), B[1], B[2]
LAST_ROOT = (5, 0, 7), F[1], F[2]
RECUR_EDITS = (
    edit("Recur", "Overflow", 6, ((2, (F,), (OVERFLOW,)), C),
         list(range(21, 53)), "s20.overflow.1",
         {"x0_i": 3, "x0_j": 2, "t16_0": 3}, ("cr17", "t15_0"), ("t0_0",)),
    edit("Recur", "LastRoot", 6, ((2, (LAST_ROOT,), (B,)), C),
         list(range(6, 20)) + list(range(35, 53)), "s9.bounds.2",
         {"x0_i": 2, "x0_j": 1, **temps(3, 1, 8)}, ("cr5", "t2_0"), ("t0_0", "t1_0")),
)

# Only p2 and p6 are new at the loop cut. The nested else arm reaches
# the shared p5 at a counter permitted by the invariant alone.
def sparse(limit=1, hi=5, last=8):
    site = ((6, 1, 6), (5, 0, hi), (2, 0, 4))
    body = ((1, (), ((3, (site,), ()),)),)
    return fixture("Loop", SIZES, body, limit=limit, posts=[(5, 7), (6, last)])


SPARSE_EDITS = (
    ("Shared", *sparse(hi=6), [5, 6] + list(range(13, 23)), "main::fill#s16.bounds.2",
     {"x1_n": 3, "t1_0": 2, "x2_n": 2, **temps(5, 3, 8, 3, 8, 2, 8)}, {},
     ("cr9", "t4_0"), ("t0_0", "t3_0")),
    ("Entry", *sparse(limit=4), list(range(4, 25)), "main::fill#s1.invariant_entry.1",
     {"x0_i": 4, "x0_n": 4}, {}, (), ()),
    ("BadPost", *sparse(last=9), [24], "main::fill#s21.postcondition.2", {}, {}, (), ()),
)

CASES = (
    ("Straight", fixture("Straight", SIZES[:4], STRAIGHT), 64,
     "c01478c6daad73bd045bd2aee4a676df0d708d3c97c2407ab7d6005cc6d9b7b1", STRAIGHT_EDITS),
    ("Loop", fixture("Loop", SIZES[:5], LOOP), 53,
     "37d42f7035b7cce048d2ca9c986d47a4d3c8992eba74c433116f85ee2236c484", LOOP_EDITS),
    ("Recur", fixture("Recur", SIZES[:6], RECUR), 52,
     "16f2b162cde75742b73a14c2fbb68292ad47d932425c214d65ae2e4062181dc6", RECUR_EDITS),
    ("Sparse", sparse(), 24,
     "904edf04a25e581c51c6127575b82e7a6a9215887c755f70740340055e5e96c0", SPARSE_EDITS),
)
