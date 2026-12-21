"""Mixed calls interleaved with nested countdowns and runtime scaling."""

from forest_inputs import temps


SIZES = (8, 9, 10, 11, 12, 13)


def fixture(count, limits, code, posts, *, accumulate=()):
    sizes = SIZES[:count]
    args = ", ".join(f"p{r}: &mut [u8; {n}]" for r, n in enumerate(sizes))
    lines = ["fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)",
             "    requires a.len() > 0", "    requires b.len() > 0",
             "    requires c.len() > 0", "{", "    a[0] = b[0];", "    c[0] = *z;", "}", "",
             f"fn fill({args}, i: usize, x: u8, j: usize, scale: usize)", "    uses alloc",
             f"    requires i <= {limits[0]}", f"    requires j <= {limits[1]}",
             f"    requires scale <= {limits[2]}"]
    lines.extend(f"    ensures p{r}.len() == {n}" for r, n in posts)
    lines.append("{")
    loops = 0

    def emit(body, index, indent):
        nonlocal loops
        steps = []
        for first, second, third in body:
            if isinstance(first, str):
                d = loops
                loops += 1
                lines.extend(indent + s for s in [
                    f"let mut n{d} = {first};", f"while n{d} > 0",
                    f"    invariant n{d} <= {second}", f"    decreases n{d} as int", "{",
                    f"    n{d} = n{d} - 1;"])
                if d in accumulate:
                    lines.append(indent + f"    let w{d} = n{d} * scale;")
                    lines.append(indent + f"    let k{d} = {index} + w{d};")
                else:
                    lines.append(indent + f"    let k{d} = n{d} * scale;")
                tree = emit(third, f"k{d}", indent + "    ")
                lines.append(indent + "}")
                mode = str(d in accumulate).lower()
                steps.append(f".loop {str(first == 'j').lower()} {second} {mode} {tree}")
            else:
                args = (first, second, third)
                a, b, c = [f"p{r}[{index} + {lo}..{index} + {hi}]" for r, lo, hi in args]
                lines.extend(indent + s for s in [
                    "match box_try_new(x) {", "    Some(z) => {",
                    f"        put(&mut {a}, &{b}, &mut {c}, z);", "    }", "    None => {}", "}"])
                spans = ",".join(f"⟨{r},{lo},{hi}⟩" for r, lo, hi in args)
                steps.append(f".call ⟨{spans}⟩")
        rest = ".done"
        for step in reversed(steps):
            rest = f"({step} {rest})"
        return rest

    tree = emit(code, "i", "    ")
    lines.extend(["}", "", "fn main() {}", ""])
    return "\n".join(lines).encode(), f"⟨{list(sizes)},{limits[0]},{limits[1]},{limits[2]},{tree},{posts}⟩"


A = ((0, 1, 3), (1, 0, 2), (2, 2, 5))
B = ((2, 1, 3), (0, 0, 2), (1, 2, 3))
C = ((1, 2, 3), (2, 0, 2), (0, 0, 1))


def nested(outer=1, inner=3):
    middle = (2, 1, inner), B[1], B[2]
    after = C[0], C[1], (0, 0, outer)
    return fixture(3, (3, 2, 2), (("i", 3, (A, ("j", 2, (middle,)), after)),), [(0, 8)])


def siblings(limit=3, post=11):
    first = ((3, 0, 1), (4, 1, 4), (0, 2, 4))
    full = ((4, 0, 12), (3, 1, 11), (2, 1, 10))
    code = (first, ("j", 3, (full,)), ("i", 2, (B,)), C)
    return fixture(5, (2, limit, 0), code, [(3, post), (1, 9)])


def empty(max_scale=2**63 - 1):
    wide = (0, 1, 9), A[1], A[2]
    code = (("i", 3, ()), ("j", 0, (wide,)))
    return fixture(3, (3, 0, max_scale), code, [])


def carried(end=3):
    middle = (2, 1, end), B[1], B[2]
    code = (("i", 2, (A, ("j", 2, (middle,)), C)),)
    return fixture(3, (2, 2, 2), code, [(0, 8)], accumulate=(0, 1))


def boundary(max_scale=2**64 - 3):
    code = (("i", 2, ()), ("j", 1, (C,)))
    return fixture(3, (2, 1, max_scale), code, [], accumulate=(0,))


# Deny the first allocation. Granting the call after a zero-trip inner
# loop uses k0 = 4. Granting the nested call instead uses k1 = 2.
FIRST = {"x0_i": 3, "x0_n0": 3, "x1_n0": 3, "t1_0": 2, "x2_n0": 2}
OUTER = {**FIRST, "x0_scale": 2, "x0_k0": 4}
NESTED_EDITS = (
    ("Outer", *nested(outer=5), [5, 6] + list(range(53, 59)), "main::fill#s46.bounds.2",
     {**OUTER, **temps(31, 6, 7, 6, 7, 4, 6, 4, 6, 4, 9)},
     {}, ("cr36", "t30_0"), ("t0_0",)),
    ("Inner", *nested(inner=9), [25, 26] + list(range(30, 44)), "main::fill#s28.bounds.2",
     {**OUTER, "x0_j": 2, "x0_n1": 2, "x1_n1": 2, "t16_0": 1, "x2_n1": 1, "x0_k1": 2,
      **temps(18, 3, 11)}, {}, ("cr24", "t17_0"), ("t0_0", "t15_0")),
)

# The first sibling permits three iterations at index zero. A larger
# seed breaks entry. The postcondition fails even if both loops skip.
SIBLING_EDITS = (
    ("Entry", *siblings(limit=4), list(range(4, 76)), "main::fill#s13.invariant_entry.1",
     {"x0_j": 4, "x0_n0": 4}, {}, (), ()),
    ("Post", *siblings(post=10), [74], "main::fill#s60.postcondition.1", {}, {}, (), ()),
)

# The first loop computes its product even without a call. The second
# never enters, so its deliberately oversized slice needs no grant.
EMPTY_EDITS = (
    ("Product", *empty(2**63), list(range(4, 29)), "main::fill#s5.overflow.1",
     {**FIRST, "x0_scale": 2**63}, {}, (), ("t0_0",)),
)

# Both counters have just fallen from 2 to 1. The two contributions
# are each 2, so adding them to i = 2 reaches the inner call at 6.
CARRIED_EDITS = (
    ("PastEnd", *carried(5), [26, 27] + list(range(32, 46)), "main::fill#s30.bounds.2",
     {"x0_i": 2, "x0_j": 2, "x0_scale": 2,
      "x0_n0": 2, "x1_n0": 2, "t1_0": 1, "x2_n0": 1, "x0_w0": 2, "x0_k0": 4,
      "x0_n1": 2, "x1_n1": 2, "t16_0": 1, "x2_n1": 1, "x0_w1": 2, "x0_k1": 6,
      **temps(18, 7, 11)}, {}, ("cr26", "t17_0"), ("t0_0", "t15_0")),
)

# The first product still fits. Adding i = 2 would give 2^64.
BOUNDARY_EDITS = (
    ("Add", *boundary(2**64 - 2), list(range(4, 30)), "main::fill#s6.overflow.1",
     {"x0_i": 2, "x0_scale": 2**64 - 2, "x0_n0": 2, "x1_n0": 2,
      "t1_0": 1, "x2_n0": 1, "x0_w0": 2**64 - 2}, {}, (), ("t0_0",)),
)

CASES = (
    ("Nested", nested(), 59, "a7f83a01e790256e0e0b087d700c6e92c84d7f7ec2b406704728455277a3eaf6",
     NESTED_EDITS),
    ("Siblings", siblings(), 75, "017398c4e15373160e7d1870d4e39102acb7d315ff17dc3645699d8084f54fd9",
     SIBLING_EDITS),
    ("Empty", empty(), 28, "d52cac7683952f156b2db273ccd55bb926ccd88811548889e8f564beee116f34",
     EMPTY_EDITS),
    ("Carried", carried(), 61, "0e5076c954068369550e9301968eecde9f6013627f1070c2ea4949fa712da12d",
     CARRIED_EDITS),
    ("Boundary", boundary(), 29, "cd862fa2aed00897a5a8776a0d2396ea604a2edf5410009022f72e334fc2b37b",
     BOUNDARY_EDITS),
)
