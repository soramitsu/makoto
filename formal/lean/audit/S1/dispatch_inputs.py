"""Branches on the current array contents between fallible calls and loops."""

from forest_inputs import temps
from interleave_inputs import A, B, C, SIZES


def fixture(count, limits, code, posts):
    sizes = SIZES[:count]
    args = ", ".join(f"p{r}: &mut [u8; {n}]" for r, n in enumerate(sizes))
    lines = ["fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)",
             "    requires a.len() > 0", "    requires b.len() > 0",
             "    requires c.len() > 0", "{", "    a[0] = b[0];", "    c[0] = *z;", "}", "",
             f"fn fill({args}, i: usize, x: u8, j: usize)", "    uses alloc",
             f"    requires i <= {limits[0]}", f"    requires j <= {limits[1]}"]
    lines.extend(f"    ensures p{r}.len() == {n}" for r, n in posts)
    lines.append("{")
    loops = 0

    def emit(body, index, indent):
        nonlocal loops
        steps = []
        for first, second, third in body:
            if isinstance(first, tuple) and first[0] == "if":
                _, r, o, t = first
                lines.append(indent + f"if p{r}[{index} + {o}] < {t} {{")
                yes = emit(second, index, indent + "    ")
                lines.append(indent + "} else {")
                no = emit(third, index, indent + "    ")
                lines.append(indent + "}")
                steps.append(f".branch {r} {o} {t} {yes} {no}")
            elif isinstance(first, str):
                d = loops
                loops += 1
                lines.extend(indent + s for s in [
                    f"let mut n{d} = {first};", f"while n{d} > 0",
                    f"    invariant n{d} <= {second}", f"    decreases n{d} as int", "{",
                    f"    n{d} = n{d} - 1;"])
                tree = emit(third, f"n{d}", indent + "    ")
                lines.append(indent + "}")
                steps.append(f".loop {str(first == 'j').lower()} {second} {tree}")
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
    return "\n".join(lines).encode(), f"⟨{list(sizes)},{limits[0]},{limits[1]},{tree},{posts}⟩"


D = ("if", 0, 1, 127)
E = ("if", 1, 2, 17)


def between(offset=1):
    test = ("if", 0, offset, 127)
    return fixture(3, (3, 2), (("i", 3, (A, (test, (B,), ()), C)),), [(0, 8)])


def loops(cap=3, end=3):
    first = (0, 1, end), A[1], A[2]
    code = ((D, (("i", cap, (first,)),), (("j", 2, (B,)),)), C)
    return fixture(3, (3, 2), code, [(0, 8)])


def nested(end=3):
    second = (1, 2, end), C[1], C[2]
    choice = (D, ((E, (B,), (second,)),), (A,))
    return fixture(3, (3, 2), (("j", 2, (choice,)),), [(0, 8)])


def flip(post=8):
    return fixture(3, (3, 2), ((D, (B,), ()), (D, (), (C,))), [(0, post)])


def reread(offset=0):
    first = ((0, 0, 1), (1, 0, 1), (2, 0, 1))
    second = (first[2], first[0], first[1])
    third = (first[1], first[2], first[0])
    inner = ("j", 2, ((("if", 2, offset, 17), (second,), (third,)),))
    outer = ("i", 2, ((("if", 2, 1, 17), (first,), (inner,)),))
    return fixture(3, (2, 2), (outer, first), [])


BYTE = 17

# The prior allocation is denied. After decrement the next guard
# computes index 2 + 6, exactly the length of p0.
BETWEEN_EDITS = (
    ("Guard", *between(6), [5, 6] + list(range(23, 55)), "main::fill#s18.bounds.1",
     {"x0_i": 3, "x0_n0": 3, "x1_n0": 3, "t1_0": 2, "x2_n0": 2, "t15_0": 8},
     {}, (), ("t0_0",)),
)

# Byte 17 selects the loop seeded at i = 3. One edit breaks entry,
# the other reaches upper bound 9 in an eight-byte array on a grant.
ENTRY = {"x0_i": 3, "x0_n0": 3, **temps(0, 4, 4, BYTE)}
LOOPS_EDITS = (
    ("Entry", *loops(cap=2), list(range(6, 25)) + list(range(44, 60)),
     "main::fill#s6.invariant_entry.1", ENTRY, {}, (), ("t3_0",)),
    ("Yes", *loops(end=7), [7, 8] + list(range(11, 25)), "main::fill#s14.bounds.2",
     {**ENTRY, "x1_n0": 3, "t5_0": 2, "x2_n0": 2, **temps(7, 3, 9)},
     {}, ("cr10", "t6_0"), ("t3_0", "t4_0")),
)

# The same byte selects the outer true arm and inner false arm on
# equality. The granted call tries to borrow past the end of p1.
NESTED_EDITS = (
    ("No", *nested(9), [5, 6] + list(range(28, 42)), "main::fill#s31.bounds.2",
     {"x0_j": 2, "x0_n0": 2, "x1_n0": 2, "t1_0": 1, "x2_n0": 1,
      **temps(2, 2, 2, BYTE), **temps(6, 3, 3, BYTE), **temps(24, 3, 10)},
     {}, ("cr27", "t23_0"), ("t0_0", "t5_0")),
)

# Both tests read the same element. The first call is denied and
# the second is skipped, leaving the original length of eight.
FLIP_EDITS = (
    ("Post", *flip(7), [38], "main::fill#s34.postcondition.1",
     {**temps(0, 1, 1, BYTE), **temps(17, 1, 1, BYTE)}, {}, (), ("t3_0", "t20_0")),
)

# The outer test takes the false arm. The inner loop cuts p2 again
# because one arm mutates it. Its checked load uses 1 + 9 on length ten.
REREAD_EDITS = (
    ("Cut", *reread(9), [26, 27] + list(range(29, 61)), "main::fill#s28.bounds.1",
     {"x0_i": 2, "x0_n0": 2, "x1_n0": 2, "t1_0": 1, "x2_n0": 1,
      **temps(2, 2, 2, BYTE), "x0_j": 2, "x0_n1": 2, "x1_n1": 2,
      "t20_0": 1, "x2_n1": 1, "t21_0": 10},
     {}, (), ("t0_0", "t19_0")),
)

CASES = (
    ("Between", between(), 55, "057f87df46804ce62193acb576321776e74008572e758c1b33e25c91a673d100",
     BETWEEN_EDITS),
    ("Loops", loops(), 59, "7faf895ff2365c273d9cb1a237913f32c6c5db4da0f1484f8e2c5f31beaa64d5",
     LOOPS_EDITS),
    ("Nested", nested(), 57, "1955b7069b91fe72104308b6f5c13c09a40dd3501f074e5e3e60a996d7cd88e7",
     NESTED_EDITS),
    ("Flip", flip(), 38, "5db22a1072e55a0608b68c7e4cf7abdee53dfdc75d69864f536293a7962bff0b",
     FLIP_EDITS),
    ("Reread", reread(), 75, "b6d4842700bc228f0c7d3c1b072d76584c54c4ccf4350083768ffbad33c03da1",
     REREAD_EDITS),
)
