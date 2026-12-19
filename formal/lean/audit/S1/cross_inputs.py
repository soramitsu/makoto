"""Pinned mixed-loan calls, expected Core operands and concrete failing valuations."""


def fixture(kind, mode, *, limit=3, inv=3, delta=1, first=1, gap=1, hi=4,
            pos=0, size=4, index=0):
    boxed = mode in ("Drop", "Box")
    rhs, source = {
        "": ("x", ".value 2"),
        "Get": (f"b[{index}]", f".get 1 {index}"),
        "Drop": ("x", ".drop 2 3"),
        "Box": ("*z", ".take 3"),
    }[mode]
    helper_param = ", z: Box<u8>" if boxed else ""
    helper_arg = ", z" if boxed else ""
    local, form = {
        "Branch": ("i", f".branch {limit}"),
        "Loop": ("n", f".loop {limit} {inv} {delta}"),
        "Recursion": ("j", f".recur {limit} {delta}"),
    }[kind]
    call = (f"put(&mut p[{local}..{local} + {first}], "
            f"&p[{local} + {gap}..{hi}], x{helper_arg});")
    lines = [f"fn put(a: &mut [u8], b: &[u8], x: u8{helper_param})",
             "    requires a.len() > 0", "    requires b.len() > 0", "{",
             f"    a[{pos}] = {rhs};", "}", "",
             "fn fill(p: &mut [u8; 4], i: usize, x: u8)"]
    if boxed:
        lines.append("    uses alloc")
    if kind != "Branch":
        lines.append(f"    requires i <= {limit}")
    lines.append(f"    ensures p.len() == {size}")
    if kind == "Branch":
        lines.extend(["{", f"    if i < {limit} {{"])
    elif kind == "Loop":
        lines.extend(["{", "    let mut n = i;", "    while n > 0",
                      f"        invariant n <= {inv}", "        decreases n as int",
                      "    {", f"        n = n - {delta};"])
    else:
        lines.extend(["    decreases i as int", "{", "    if i > 0 {",
                      f"        let j = i - {delta};"])
    if boxed:
        lines.extend(["        match box_try_new(x) {", "            Some(z) => {",
                      "                " + call, "            }", "            None => {}",
                      "        }"])
    else:
        lines.append("        " + call)
    if kind == "Recursion":
        lines.append("        fill(&mut p, j, x);")
    lines.extend(["    }", "}", "", "fn main() {}", ""])
    shape = f"⟨4,{form},{first},{gap},{hi},{pos},{size},{source}⟩"
    return "\n".join(lines).encode(), shape


def edit(name, changed, failed, ints, *, flag=None, grant=None, reply=None, **options):
    # Binder order includes non-integer positions. Each byte list contains
    # zeros. A successful allocation has payload x = 0 in both option slots.
    lengths = [1 if failed.startswith("put#") else 4] * len(ints)
    flags, results = [False] * len(ints), [None] * len(ints)
    if flag is not None:
        flags[flag] = True
    if grant is not None:
        results[grant] = results[grant+1] = 0
    if reply is not None:
        lengths[reply] = 1
    return name, options, list(changed), "main::" + failed, ints, lengths, flags, results


def case(kind, mode, count, digest, controls=()):
    src, shape = fixture(kind, mode)
    edits = []
    for name, options, *probe in controls:
        candidate, expected = fixture(kind, mode, **options)
        # Stalled countdowns also lower the cap to isolate termination.
        # Replace exactly the run of lines containing all changes.
        before, after = src.splitlines(True), candidate.splitlines(True)
        diff = [i for i, (a, b) in enumerate(zip(before, after, strict=True)) if a != b]
        start, stop = diff[0], diff[-1] + 1
        old, new = b"".join(before[start:stop]), b"".join(after[start:stop])
        if src.count(old) != 1 or src.replace(old, new) != candidate:
            raise ValueError(f"unexpected edit {kind}{mode}.{name}")
        edits.append((name, old, new, *probe, expected))
    return kind + mode, src, count, digest, edits, shape


CASES = (
    case("Branch", "", 11, "61b997b5f43c40faa160f9e50c673d15f159a8b82a555eff0a153fd3e6ddca60", (
        edit("Alias", range(2, 12), "fill#s6.disjoint.1",
             [0, 0, 0, 0, 2, 0, 2, 1, 1, 4], flag=3, first=2),
        edit("Size", [11], "fill#s7.postcondition.1", [0, 3] + [0] * 11, size=5),
    )),
    case("Branch", "Get", 12, "0358de0989878a667ef07531cd20372d42f4a60d573b32549967e4621a1ae4d8", (
        edit("Read", [2], "put#s1.bounds.1", [0] * 4, index=1),
    )),
    case("Branch", "Box", 11, "097ddd58d5ee4ba803e1b6399609bdbac9daaae4c72671c1db472030d8e2d9a6", (
        edit("Long", range(6, 12), "fill#s7.bounds.2",
             [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], flag=3, grant=4, hi=5),
    )),
    case("Branch", "Drop", 11, "3543cc9f540fa511153d25e09236409b0abdd22dcc98c1f2ce7c2abd4ac2365b", (
        edit("Write", [1], "put#s0.bounds.1", [0] * 4, pos=1),
    )),
    case("Loop", "", 15, "7d2cb104d96f05971ba2d390072f52d00d9634816830bd8fe167fc12f60812ec", (
        edit("Entry", range(2, 16), "fill#s1.invariant_entry.1", [0, 4, 0, 4], limit=4),
        edit("Underflow", range(3, 15), "fill#s3.overflow.1",
             [0, 1, 0, 1, 0, 1, 0], flag=6, delta=2),
    )),
    case("Loop", "Get", 16, "53fb57d4e02bcbaf805a9c05a8cd206d61875a66725adaf70e447633866867bb", (
        edit("Stall", range(3, 17), "fill#s1.termination.1",
             [0, 1, 0, 1, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2, 4, 0, 0],
             flag=6, reply=15, limit=2, inv=2, delta=0),
    )),
    case("Loop", "Box", 15, "6a10c6e8962e6f9866e20f7c497b0ba0cf8f0cfa1cd4f57afcb1fc2ce7b711c2", (
        edit("Alias", [3, 4, *range(6, 15)], "fill#s11.disjoint.1",
             [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 4],
             flag=6, grant=9, first=2),
    )),
    case("Loop", "Drop", 15, "dc13c17d809579923f41f0e3ed3c1aff84ed0787aa1c9912588e50509ec6040d", (
        edit("Range", range(2, 16), "fill#s11.precondition.2",
             [0, 3, 0, 3, 0, 4, 0, 3, 3, 0, 0, 0, 4, 3, 4, 4, 4, 4],
             flag=6, grant=9, inv=4),
    )),
    case("Recursion", "", 14, "5eb332266d8bd2d6a9cb91dc41a7f12d6e6efe771b744100386219ce3c601d54", (
        edit("Underflow", range(2, 15), "fill#s2.overflow.1", [0, 1, 0, 0], flag=3, delta=2),
        edit("Stall", range(2, 15), "fill#s8.termination.1",
             [0, 1, 0, 0, 1, 2, 1, 2, 2, 2, 4, 0, 0], flag=3, reply=11, limit=2, delta=0),
    )),
    case("Recursion", "Get", 15, "9b68cd442c6b0227dda09c7c2aae362a758bfc0c2ffe614057ca0651d2ea4069", (
        edit("Empty", range(4, 16), "fill#s7.precondition.1",
             [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 4], flag=3, first=0),
    )),
    case("Recursion", "Box", 14, "fd63a525ca306298203019e29fc7b4f82511eaf485ea495693f830647cb2c521", (
        edit("Size", [14], "fill#s11.postcondition.1", [0] * 20, size=5),
    )),
    case("Recursion", "Drop", 14, "1836c922e9ae0bf181027a5b4c68c069c43021a4a6bdda246262c051246d1fc8", (
        edit("Gap", range(6, 15), "fill#s9.precondition.2",
             [0, 3, 0, 0, 2, 0, 0, 0, 3, 2, 3, 4, 4, 4], flag=3, grant=5, gap=2),
    )),
)
