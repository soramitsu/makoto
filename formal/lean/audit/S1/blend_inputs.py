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

def shift(offset=1, threshold=25):
    # The bad call can overrun only at k = 3. That forces i = 2, so
    # both tests then read the same cell even though the index changed.
    bad = ((2, 0, 8), (0, 0, 1), (1, 0, 1))
    lower = (("if", 0, 0, threshold), (), (bad,))
    loop = (("loop", "j", 0), 2, (lower,))
    return fixture(3, (1, 2, 2), ((0, 1),), ((("if", 0, offset, 20), (loop,), ()),), [])


def side(pos=0, threshold=25):
    # A writes p0[i+1..i+3]. Test both neighbors of the half-open range.
    bad = ((2, 0, 10), (0, 0, 1), (1, 0, 1))
    lower = (("if", 0, pos, threshold), (), (bad,))
    return fixture(3, (1, 2, 2), ((0, 1),), ((("if", 0, pos, 20), (A, lower), ()),), [])


def joined(pos=0, threshold=25, first=(A,), last=()):
    # The original byte must still be below 25 whichever arm ran,
    # including when an allocation within that arm was declined.
    bad = ((2, 0, 10), (0, 0, 1), (1, 0, 1))
    lower = (("if", 0, pos, threshold), (), (bad,))
    fork = (("if", 1, 0, 10), first, last)
    return fixture(3, (1, 2, 2), ((0, 1),), ((("if", 0, pos, 20), (fork, lower), ()),), [])


SHIFT = {"x0_i": 2, "x0_j": 2, "x0_c0": 1,
         "x0_n0": 2, "x1_n0": 2, "t5_0": 1, "x2_n0": 1,
         "x0_a0": 2, "x0_d0": 1, "x0_w0": 1, "x0_h0": 3, "x0_k0": 3,
         **temps(11, 3, 11)}
SHIFT_EDITS = (
    ("Offset", *shift(2), list(range(4, 32)), "main::fill#s24.bounds.2",
     {**SHIFT, **temps(0, 4, 4, BYTE), **temps(6, 3, 3, 25)},
     {}, ("cr20", "t10_0"), ("t3_0", "t4_0")),
    ("Threshold", *shift(threshold=17), [7, 8] + list(range(17, 32)), "main::fill#s24.bounds.2",
     {**SHIFT, **temps(0, 3, 3, BYTE), **temps(6, 3, 3, BYTE)},
     {}, ("cr20", "t10_0"), ("t3_0", "t4_0")),
)

SIDE_EDITS = (
    ("Write", *side(1), list(range(4, 38)), "main::fill#s26.bounds.2",
     {"x0_i": 1, **temps(0, 2, 2, BYTE), **temps(5, 2, 4, 2, 4, 1, 3, 1, 3, 3, 6, 3, 6),
      **temps(17, 2, 2, 25), **temps(22, 1, 11)},
     {"cw16_0": 2, "cw16_1": 3}, ("cr5", "t4_0", "cr22", "t21_0"), ("t3_0",)),
    ("Read", *side(threshold=17), list(range(23, 38)), "main::fill#s26.bounds.2",
     {"x0_i": 1, **temps(0, 1, 1, BYTE), **temps(17, 1, 1, BYTE), **temps(22, 1, 11)},
     {}, ("cr22", "t21_0"), ("t3_0",)),
)

# The true arm in Overlap receives an arbitrary length-preserving reply.
# The callee contract leaves these bytes unconstrained. In BothBad the
# false arm can actually copy byte 25 from the shared source into p0[i].
THEN_EDITS = (
    ("Overlap", *joined(1), list(range(4, 40)), "main::fill#s31.bounds.2",
     {"x0_i": 1, **temps(0, 2, 2, BYTE), **temps(4, 1, 1, 9),
      **temps(9, 2, 4, 2, 4, 1, 3, 1, 3, 3, 6, 3, 6), **temps(21, 2, 2, 25), **temps(26, 1, 11)},
     {"cw21_0": 2, "cw21_1": 3}, ("cr10", "t8_0", "cr27", "t25_0"), ("t3_0", "t7_0")),
    ("Different", *joined(threshold=17), list(range(25, 40)), "main::fill#s31.bounds.2",
     {"x0_i": 1, **temps(0, 1, 1, BYTE), **temps(4, 1, 1, BYTE),
      **temps(21, 1, 1, BYTE), **temps(26, 1, 11)}, {}, ("cr27", "t25_0"), ("t3_0",)),
)
BOTH_EDITS = (
    ("BothBad", *joined(last=(((0, 0, 2), A[1], A[2]),)), list(range(23, 55)),
     "main::fill#s43.bounds.2",
     {"x0_i": 1, **temps(0, 1, 1, BYTE), **temps(4, 1, 1, 25),
      **temps(22, 1, 3, 1, 3, 1, 3, 1, 3, 3, 6, 3, 6), **temps(34, 1, 1, 25), **temps(39, 1, 11)},
     {"cw33_0": 2, "cw33_1": 3}, ("cr22", "t21_0", "cr39", "t38_0"), ("t3_0",)),
)

# Concrete distinct bytes at the two addresses, or before and after a grant.
UPDATED = [BYTE, BYTE, 25, BYTE, BYTE, BYTE, BYTE, BYTE]
COPIED = [BYTE, 25] + [BYTE] * 6
BOXED = [BYTE] * 3 + [0] + [BYTE] * 6
ARRAYS = {
    ("Shift", "Offset"): {"x0_p0": [BYTE, BYTE, BYTE, 25, BYTE, BYTE, BYTE, BYTE]},
    ("Side", "Write"): {"x0_p1": [BYTE, 25] + [BYTE] * 7, "cw16_0": [25, BYTE],
                        "x1_p0": UPDATED, "x2_p0": UPDATED, "cw16_1": [0, BYTE, BYTE],
                        "x1_p2": BOXED, "x2_p2": BOXED},
    ("Then", "Overlap"): {"x0_p1": [BYTE, 9] + [BYTE] * 7, "cw21_0": [25, BYTE],
                          "x1_p0": UPDATED, "x2_p0": UPDATED, "x3_p0": UPDATED},
    ("Both", "BothBad"): {"x0_p1": [BYTE, 25] + [BYTE] * 7, "cw33_0": [25, BYTE],
                          "x3_p0": COPIED, "x4_p0": COPIED, "x5_p0": COPIED,
                          "cw33_1": [0, BYTE, BYTE], "x3_p2": BOXED, "x4_p2": BOXED, "x5_p2": BOXED},
}
GUARDED = ("Shift", "Side", "After", "Then", "Else", "Both", "Nested", "Near")

CASES = (
    ("Twin", twin(), 56, "ab8aa5e7bdb5a1eee8dc4784ee61354073c559fcb294ac98058f24e5491d1584",
     TWIN_EDITS),
    ("Repeated", repeated(), 61, "f1c649b6de474cbbf555b7225b61fc60d6bb026fa72c249fce8051568360c2a1",
     REPEATED_EDITS),
    ("Edge", edge(), 27, "3bd6d28170b84b9982431c4c9c35a34436b3e2f52f60b0265b8e92dc46de9f08",
     EDGE_EDITS),
    ("Shift", shift(), 31, "2a21f97a6d4115265282bf66bc5def0e4a8cdd5c5523448c009b2c44316c7c91",
     SHIFT_EDITS),
    ("Side", side(), 37, "f505fdbc17e512b7f67577e493ff3b23fa873072981f098fe9ed00a1c7ce0760",
     SIDE_EDITS),
    ("After", side(3), 37, "0be591dd011a69a37356696dbfbd6aa0c18b770bc61c2be64d8022eec6099d15", ()),
    ("Then", joined(), 39, "ff6db60428f3c19b600a04b696a4ec3cec076124f4a4d68c08a83baf0a85a038",
     THEN_EDITS),
    ("Else", joined(first=(), last=(A,)), 39,
     "ce6bec602d511957351147b17ba4674962c7df281a72c80d0d2bd0e52c2f701a", ()),
    ("Both", joined(last=(A,)), 54, "ff5e05fb69a11c9b6d1c8df5b97fe96178dfe07bbb47779e03c6c5716088bf13",
     BOTH_EDITS),
    ("Nested", joined(first=((("if", 1, 1, 16), (A,), ()),)), 41,
     "b141da94d1b45991b82e3ac9b3c40f19b6e7c11e892a5154449b4ae5b26bdf67", ()),
    ("Near", joined(3), 39, "163fb01332268c10f7653810239a4662ae3420bcf80d9d123b5dfe06a586c387", ()),
)
