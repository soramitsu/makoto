"""Two-root writeback programs and their changed obligations."""


def fixture(kind, tail, *, n=4, m=5, limit=4, inv=4, delta=1, size_p=None, size_q=None):
    k, form = {
        "branch": ("i", f".branch {limit}"),
        "loop": ("n", f".loop {limit} {inv} {delta}"),
        "recur": ("j", f".recur {limit} {delta}"),
    }[kind]
    size_p = n if size_p is None else size_p
    size_q = m if size_q is None else size_q
    lines = ["fn put(a: &mut u8, b: &mut u8, x: u8) {", "    a = b;", "    b = x;", "}", "",
             f"fn fill(p: &mut [u8; {n}], q: &mut [u8; {m}], i: usize, x: u8)"]
    if kind != "branch":
        lines.append(f"    requires i <= {limit}")
    lines.extend([f"    ensures p.len() == {size_p}", f"    ensures q.len() == {size_q}"])
    if kind == "branch":
        lines.extend(["{", f"    if i < {limit} {{"])
    elif kind == "loop":
        lines.extend(["{", "    let mut n = i;", "    while n > 0",
                      f"        invariant n <= {inv}", "        decreases n as int",
                      "    {", f"        n = n - {delta};"])
    else:
        lines.extend(["    decreases i as int", "{", "    if i > 0 {",
                      f"        let j = i - {delta};"])
    lines.append(f"        put(&mut p[{k}], &mut q[{k}], x);")

    def emit(body, pad):
        steps = []
        for tag, arg in body:
            if tag == "if":
                cap, yes = arg
                lines.append(pad + f"if {k} < {cap} {{")
                then = emit(yes, pad + "    ")
                lines.append(pad + "}")
                steps.append(f".guard {cap} {then}")
            else:
                a, b = {"q": ("q", "p"), "p": ("p", "q")}[tag]
                idx = k if arg is None else arg
                lines.append(pad + f"put(&mut {a}[{idx}], &mut {b}[{k}], x);")
                fixed = "none" if arg is None else f"(some {arg})"
                steps.append(f".call {str(tag == 'q').lower()} {fixed}")
        code = ".done"
        for step in reversed(steps):
            code = f"({step} {code})"
        return code

    code = emit(tail, "        ")
    if kind == "recur":
        lines.append("        fill(&mut p, &mut q, j, x);")
    lines.extend(["    }", "}", "", "fn main() {}", ""])
    shape = f"⟨{n},{m},{form},{code},{size_p},{size_q}⟩"
    return "\n".join(lines).encode(), shape


def when(cap, *body):
    return "if", (cap, body)


P = ("p", None)
Q = ("q", None)


def nested(inner=4, after=3):
    # Write q[inner] in the innermost branch, then p[after] after both joins.
    return (when(3, when(2, ("q", inner))), ("p", after))


def edit(name, changed, failed, values, *, flags=True, **options):
    return name, list(changed), "main::fill#" + failed, values, flags, options


def case(name, kind, tail, count, digest, controls, **params):
    source, shape = fixture(kind, tail, **params)
    edits = []
    for label, changed, goal, values, flags, options in controls:
        data = {"tail": tail, **params, **options}
        candidate, expected = fixture(kind, **data)
        sizes = data.get("n", 4), data.get("m", 5)
        edits.append((label, candidate, expected, changed, goal, values, flags, sizes))
    return name, source, count, digest, edits, shape


# The byte, call replies and all array cells are zero. Record only
# nonzero integers in the counterexample, indexed by their Ukehi names.
CASES = (
    case("Repeat", "branch", (P,), 6,
         "b18727dfc0b6a29cac4f044da22d3bc0786c6f60d5b795bc744d90c4aa3b26d5", (
             edit("FirstP", range(1, 7), "s2.bounds.1", {"x0_i": 3}, n=3),
             edit("FirstQ", range(1, 7), "s3.bounds.1", {"x0_i": 3, "t1_0": 3}, m=3),
             edit("SizeP", [5], "s8.postcondition.1", {"x0_i": 4}, flags=False, size_p=6),
         ), n=5, m=4),
    case("Nested", "branch", nested(), 8,
         "104d9f190ec472d6f39e1e9bb3d47e696b53c716813cafe5699dfc4c7671bdfe", (
             edit("Inner", range(3, 9), "s9.bounds.1", {}, tail=nested(inner=5)),
             edit("After", range(5, 9), "s12.bounds.1", {"t5_0": 4}, tail=nested(after=4)),
         )),
    case("Loop", "loop", (when(2, Q),), 10,
         "4cdab3153db29f45289df0d6e88b4cae0051323d90b289bc919aa841de5f1b1f", (
             edit("Entry", range(1, 11), "s1.invariant_entry.1", {"x0_i": 5, "x0_n": 5}, limit=5),
             edit("Underflow", range(2, 9), "s3.overflow.1", {"x1_n": 1}, delta=2),
         )),
    case("Countdown", "recur", (when(2, ("q", 4)),), 9,
         "04021cb4e28db7f8e38f536f10dbe184bd65ea4a9226422afcec5f673f63eafe", (
             edit("SizeQ", [8, 9], "s12.postcondition.2", {}, flags=False, size_q=4),
             edit("Underflow", range(1, 10), "s2.overflow.1", {"x0_i": 1}, delta=2),
         )),
    case("Reversed", "recur", (Q,), 9,
         "5d20fedb537511926cbd6373e0c504a513eddc5e6e4bdf2ca99daa70b8755016", (
             edit("Stall", range(1, 10), "s9.termination.1",
                  dict.fromkeys(["x0_i", "x0_j", "t1_0", "t2_0", "t3_0", "t4_0"], 1), delta=0),
         ), limit=3),
    case("Again", "loop", (P,), 10,
         "fe2dc56da9735ae1f3e3cf6c5c7f4db40daaf5c0957024e091cef319b3f1ee46", (
             edit("Stall", range(2, 9), "s1.termination.1",
                  dict.fromkeys(["x1_n", "x2_n", "t1_0", "t2_0", "t3_0", "t4_0", "t5_0"], 1),
                  delta=0),
         ), limit=3, inv=3),
)
