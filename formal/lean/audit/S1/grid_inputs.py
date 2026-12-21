"""Production sources and independent shapes for two nested countdowns."""

from forest_inputs import temps


SIZES = (4, 5, 6, 7, 8, 9, 10)


def fixture(count, limits, invariants, guard, yes, no, posts):
    sizes = SIZES[:count]
    args = ", ".join(f"p{r}: &mut [u8; {size}]" for r, size in enumerate(sizes))
    i_max, j_max = limits
    v, w = invariants
    root, index, threshold = guard

    def expr(e):
        base, offset = e
        return f"{base} + {offset}"

    def pair(e):
        base, offset = e
        inner = {"n": "false", "k": "true"}[base]
        return f"⟨{inner},{offset}⟩"

    def span(r, lo, hi):
        return f"p{r}[{expr(lo)}..{expr(hi)}]"

    def call(site):
        a, b, c = (span(*arg) for arg in site)
        return f"""                match box_try_new(x) {{
                    Some(z) => {{
                        put(&mut {a}, &{b}, &mut {c}, z);
                    }}
                    None => {{}}
                }}"""

    def shape(site):
        parts = [f"⟨{r},{pair(lo)},{pair(hi)}⟩" for r, lo, hi in site]
        return "⟨" + ",".join(parts) + "⟩"

    ensures = "".join(f"    ensures p{r}.len() == {size}\n" for r, size in posts)
    src = f"""fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{{
    a[0] = b[0];
    c[0] = *z;
}}

fn fill({args}, i: usize, x: u8, j: usize)
    uses alloc
    requires i <= {i_max}
    requires j <= {j_max}
{ensures}{{
    let mut n = i;
    while n > 0
        invariant n <= {v}
        decreases n as int
    {{
        n = n - 1;
        let mut k = j;
        while k > 0
            invariant k <= {w}
            decreases k as int
        {{
            k = k - 1;
            if p{root}[{expr(index)}] < {threshold} {{
{call(yes)}
            }} else {{
{call(no)}
            }}
        }}
    }}
}}

fn main() {{}}
"""
    program = (f"⟨{list(sizes)}, {i_max}, {j_max}, {v}, {w}, {root}, {pair(index)}, {threshold}, "
               f"{shape(yes)}, {shape(no)}, {posts}⟩")
    return src.encode(), program


# Both calls can write the next guard's root. On the false arm, the first
# destination starts at k plus an offset and ends at n plus an offset.
def read(v=3, offset=1, start=1, threshold=128, end=3):
    yes = ((0, ("n", 0), ("k", end)), (1, ("k", 1), ("k", 2)), (2, ("n", 1), ("n", 2)))
    no = ((3, ("k", start), ("n", 3)), (2, ("n", 0), ("k", 4)), (0, ("k", 0), ("n", 2)))
    return fixture(4, (3, 2), (v, 2), (0, ("n", offset), threshold), yes, no, [(2, 6)])


# Only p2, p5 and p6 are fresh at the two loop cuts. The guard reads
# shared p1 and the loop invariants admit more points than the inputs.
def sparse(w=3, end=4, base="n", last=10):
    yes = ((6, ("n", 1), (base, 9)), (1, ("k", 1), ("n", end)), (2, ("n", 0), ("k", 2)))
    no = ((5, ("k", 3), ("n", 6)), (4, ("n", 3), ("k", 6)), (6, ("k", 1), ("n", 4)))
    return fixture(7, (1, 2), (2, w), (1, ("k", 2), 255), yes, no, [(1, 5), (6, last)])


def point(n, k):
    """Loop cuts and assignments giving these two post-decrement values."""
    return {"x1_n": n + 1, "t1_0": n, "x2_n": n, "x1_k": k + 1, "t3_0": k, "x2_k": k}


BYTE = 128
BOTH = ("t0_0", "t2_0")
YES = BOTH + ("t7_0",)
GUARD_ROWS = [9, 10] + list(range(12, 44))
MAX = 2**64 - 1

# For a maximal guard offset, n = 1 refutes the addition. At n = 0 the
# addition fits, but the resulting array index separately fails its check.
# Reading exactly 128 takes the false arm, whose first range is reversed.
READ_EDITS = (
    ("Outer", *read(v=2), list(range(4, 45)), "main::fill#s1.invariant_entry.1",
     {"x0_i": 3, "x0_n": 3}, {}, (), ()),
    ("Guard", *read(offset=2), GUARD_ROWS, "main::fill#s11.bounds.1",
     {**point(2, 0), "t4_0": 4}, {}, (), BOTH),
    ("Overflow", *read(offset=MAX), GUARD_ROWS,
     ("main::fill#s10.overflow.1", "main::fill#s11.bounds.1"),
     (point(1, 0), {**point(0, 0), "t4_0": MAX}), {}, (), BOTH),
    ("Reversed", *read(start=6), [9, 10] + list(range(29, 44)), "main::fill#s31.bounds.1",
     {**point(0, 0), **temps(4, 1, 1, BYTE), **temps(22, 6, 3)}, {}, ("cr27", "t21_0"), BOTH),
)

# The inner cut admits k = 2 after decrement, even though j ≤ 2. Then
# [k+1..n+3] can be empty, and replacing n by k in n+9 can exceed p6.
AT_EDGE = {**point(0, 2), **temps(4, 4, 4, BYTE)}
SPARSE_EDITS = (
    ("Inner", *sparse(w=1), [5, 6] + list(range(8, 44)), "main::fill#s6.invariant_entry.1",
     {"x1_n": 1, "x0_j": 2, "x0_k": 2}, {}, (), ("t0_0",)),
    ("Empty", *sparse(end=3), [9, 10] + list(range(19, 29)), "main::fill#s26.precondition.2",
     {**AT_EDGE, **temps(9, 1, 9, 1, 9, 3, 3, 3, 3, 0, 4, 0, 4)}, {}, ("cr15", "t8_0"), YES),
    ("Oversize", *sparse(base="k"), [9, 10] + list(range(15, 29)), "main::fill#s19.bounds.2",
     {**AT_EDGE, **temps(9, 1, 11)}, {}, ("cr15", "t8_0"), YES),
    ("BadPost", *sparse(last=11), [45], "main::fill#s39.postcondition.2", {}, {}, (), ()),
)

# No u8 is below zero. Only the threshold changes, making byte 128
# select the previously unreachable call with end k + 4 = 5 on p0.
ZERO_EDITS = (
    ("Reachable", *read(threshold=129, end=4), [9, 10] + list(range(14, 44)),
     "main::fill#s19.bounds.2", {**point(0, 1), **temps(4, 1, 1, BYTE), **temps(9, 0, 5)},
     {}, ("cr15", "t8_0"), YES),
)

CASES = (
    ("Read", read(), 44, "d85dc8eeb3e5566b17a3265d6c65f77e09fc955e9d9f612dd69bebdf865d26c0",
     READ_EDITS),
    ("Sparse", sparse(), 45, "45c86325518569e3a92157efa04a37c2788a57f7df7d73235c521072a98a59fa",
     SPARSE_EDITS),
    ("Zero", read(threshold=0, end=4), 44,
     "4dc83df7ca6210631176db3310abdaf7df251d11125c2915dfe4912183cbeb5f", ZERO_EDITS),
)
