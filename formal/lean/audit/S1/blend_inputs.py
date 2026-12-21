"""Runtime-weighted countdowns, signed indices and tests on the current array."""

from forest_inputs import temps
from interleave_inputs import A, B, SIZES


def fixture(count, limits, factors, code, posts):
    sizes = SIZES[:count]
    low_i, high_i, high_j = limits
    args = ", ".join(f"p{r}: &mut [u8; {n}]" for r, n in enumerate(sizes))
    coefficients = "".join(f", c{i}: i64" for i in range(len(factors)))
    lines = ["fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)",
             "    requires a.len() > 0", "    requires b.len() > 0",
             "    requires c.len() > 0", "{", "    a[0] = b[0];", "    c[0] = *z;", "}", "",
             f"fn fill({args}, i: usize, x: u8, j: usize{coefficients})", "    uses alloc",
             f"    requires {low_i} <= i", f"    requires i <= {high_i}",
             f"    requires j <= {high_j}"]
    for f, (lo, hi) in enumerate(factors):
        lines.extend([f"    requires {lo} <= c{f}", f"    requires c{f} <= {hi}"])
    lines.extend(f"    ensures p{r}.len() == {n}" for r, n in posts)
    lines.append("{")
    loops = 0

    def emit(body, index, indent):
        nonlocal loops
        steps = []
        for first, second, third in body:
            if first[0] == "if":
                _, r, o, t = first
                lines.append(indent + f"if p{r}[{index} + {o}] < {t} {{")
                yes = emit(second, index, indent + "    ")
                lines.append(indent + "} else {")
                no = emit(third, index, indent + "    ")
                lines.append(indent + "}")
                steps.append(f".branch {r} {o} {t} {yes} {no}")
            elif first[0] == "loop":
                _, seed, f = first
                d = loops
                loops += 1
                lines.extend(indent + s for s in [
                    f"let mut n{d} = {seed};", f"while n{d} > 0",
                    f"    invariant n{d} <= {second}", f"    decreases n{d} as int", "{",
                    f"    n{d} = n{d} - 1;", f"    let a{d} = {index} as i64;",
                    f"    let d{d} = n{d} as i64;", f"    let w{d} = d{d} * c{f};",
                    f"    let h{d} = a{d} + w{d};", f"    let k{d} = h{d} as usize;"])
                tree = emit(third, f"k{d}", indent + "    ")
                lines.append(indent + "}")
                steps.append(f".loop {str(seed == 'j').lower()} {second} {f} {tree}")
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
    fs = ", ".join(f"⟨{lo},{hi}⟩" for lo, hi in factors)
    shape = f"⟨{list(sizes)},{high_i},{high_j},{low_i},[{fs}],{tree},{posts}⟩"
    return "\n".join(lines).encode(), shape


def twin(end=1, weight=2):
    inner = ((0, 0, end), (1, 0, 1), (2, 0, 1))
    nested = (("loop", "j", 1), 2, (inner,))
    # The first call can write the exact cell read by both nested tests.
    lower = (("if", 0, 1, 17), (), (nested,))
    guard = (("if", 0, 1, 20), (lower,), ())
    loop = (("loop", "i", 0), 3, (A, guard))
    return fixture(3, (2, 3, 2), ((-1, 1), (0, weight)), (loop,), [(0, 8)])


def repeated(threshold=25):
    guard = ("if", 0, 1, 20)
    past_end = (0, 1, 8), A[1], A[2]
    check = (("if", 0, 1, threshold), (A,), (past_end,))
    # B reads p0 and can write p1 and p2. It must preserve the test on p0.
    loop = (("loop", "j", 0), 2, ((guard, (B, check), ()),))
    return fixture(3, (2, 3, 2), ((-2, 1),), (loop,), [])


def edge(low=0, high=0, cap=3):
    loop = (("loop", "j", 0), cap, ())
    return fixture(3, (2, 3, 3), ((low, high),), (loop, B), [])


BYTE = 17


def nested_values(weight):
    # The first draw fails. Byte 17 enters the second loop and a grant
    # selects the slice at 3 + 2*1 + 1*weight. Each edit ends at 9 on p0.
    k = 5 + weight
    return {"x0_i": 3, "x0_j": 2, "x0_c0": 1, "x0_c1": weight,
            "x0_n0": 3, "x1_n0": 3, "t1_0": 2, "x2_n0": 2,
            "x0_a0": 3, "x0_d0": 2, "x0_w0": 2, "x0_h0": 5, "x0_k0": 5,
            **temps(15, 6, 6, BYTE), **temps(19, 6, 6, BYTE),
            "x0_n1": 2, "x1_n1": 2, "t24_0": 1, "x2_n1": 1,
            "x0_a1": 5, "x0_d1": 1, "x0_w1": weight, "x0_h1": k, "x0_k1": k,
            **temps(26, k, 9)}


TWIN_EDITS = (
    ("Slice", *twin(end=2), [33, 34] + list(range(42, 56)), "main::fill#s46.bounds.2",
     nested_values(2), {}, ("cr42", "t25_0"), ("t0_0", "t18_0", "t23_0")),
    ("Factor", *twin(weight=3), list(range(4, 57)), "main::fill#s46.bounds.2",
     nested_values(3), {}, ("cr42", "t25_0"), ("t0_0", "t18_0", "t23_0")),
)

# An unchanged byte below 20 must also be below 25. Changing the inner
# threshold to 17 reaches the invalid arm exactly at equality.
REPEATED_EDITS = (
    ("Reach", *repeated(17), [5, 6] + list(range(32, 62)), "main::fill#s48.bounds.2",
     {"x0_i": 2, "x0_j": 1, "x0_n0": 1, "x1_n0": 1,
      "x0_a0": 2, "x0_h0": 2, "x0_k0": 2, **temps(2, 3, 3, BYTE),
      **temps(19, 3, 3, BYTE), **temps(37, 3, 10)},
     {}, ("cr44", "t36_0"), ("t0_0", "t5_0")),
)

# The empty loop still checks every cast and operation. The enlarged
# factor domain reaches two different failures on consecutive factors.
HALF = 1 << 62
EDGE_ROWS = list(range(4, 28))
BASE = {"x0_i": 2, "x0_j": 3, "x0_n0": 3, "x0_a0": 2}
COUNT = {**BASE, "x1_n0": 3, "t1_0": 2, "x2_n0": 2, "x0_d0": 2}
SUM = {**COUNT, "x0_c0": HALF - 1, "x0_w0": 2 * (HALF - 1)}
EDGE_EDITS = (
    ("Count", *edge(cap=2 * HALF + 1), EDGE_ROWS, "main::fill#s6.overflow.1",
     {**BASE, "x1_n0": 2 * HALF + 1, "t1_0": 2 * HALF, "x2_n0": 2 * HALF}, {}, (), ("t0_0",)),
    ("Product", *edge(high=HALF), EDGE_ROWS,
     ("main::fill#s7.overflow.1", "main::fill#s8.overflow.1"),
     ({**COUNT, "x0_c0": HALF}, SUM), {}, (), ("t0_0",)),
    ("Sum", *edge(high=HALF - 1), EDGE_ROWS, "main::fill#s8.overflow.1",
     SUM, {}, (), ("t0_0",)),
    ("Negative", *edge(low=-2), EDGE_ROWS, "main::fill#s9.overflow.1",
     {**COUNT, "x0_c0": -2, "x0_w0": -4, "x0_h0": -2}, {}, (), ("t0_0",)),
)

CASES = (
    ("Twin", twin(), 56, "ab8aa5e7bdb5a1eee8dc4784ee61354073c559fcb294ac98058f24e5491d1584",
     TWIN_EDITS),
    ("Repeated", repeated(), 61, "f1c649b6de474cbbf555b7225b61fc60d6bb026fa72c249fce8051568360c2a1",
     REPEATED_EDITS),
    ("Edge", edge(), 27, "3bd6d28170b84b9982431c4c9c35a34436b3e2f52f60b0265b8e92dc46de9f08",
     EDGE_EDITS),
)
