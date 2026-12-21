"""Two consecutive box grants and three permuted slice roots per control form."""


def fixture(kind, calls, *, limit=3, inv=3, delta=1, size_r=6):
    index, form = {
        "Branch": ("i", f".branch {limit}"),
        "Loop": ("n", f".loop {limit} {inv} {delta}"),
        "Recur": ("j", f".recur {limit} {delta}"),
    }[kind]
    lines = ["fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)",
             "    requires a.len() > 0", "    requires b.len() > 0",
             "    requires c.len() > 0", "{", "    a[0] = b[0];", "    c[0] = *z;", "}", "",
             "fn fill(p: &mut [u8; 4], q: &mut [u8; 5], r: &mut [u8; 6], i: usize, x: u8)",
             "    uses alloc"]
    if kind != "Branch":
        lines.append(f"    requires i <= {limit}")
    lines.extend(["    ensures p.len() == 4", "    ensures q.len() == 5",
                  f"    ensures r.len() == {size_r}"])
    if kind == "Branch":
        lines.extend(["{", f"    if i < {limit} {{"])
    elif kind == "Loop":
        lines.extend(["{", "    let mut n = i;", "    while n > 0",
                      f"        invariant n <= {inv}", "        decreases n as int",
                      "    {", f"        n = n - {delta};"])
    else:
        lines.extend(["    decreases i as int", "{", "    if i > 0 {", f"        let j = i - {delta};"])

    plans = []
    for order, a, b, c in calls:
        roots = ["pqr".index(name) for name in order]
        plans.append("⟨" + ",".join(map(str, [*roots, a, b, c])) + "⟩")
        call = (f"put(&mut {order[0]}[{index}..{a}], &{order[1]}[{index}..{b}], "
                f"&mut {order[2]}[{index}..{c}], z);")
        lines.extend(["        match box_try_new(x) {", "            Some(z) => {",
                      "                " + call, "            }", "            None => {}", "        }"])
    if kind == "Recur":
        lines.append("        fill(&mut p, &mut q, &mut r, j, x);")
    lines.extend(["    }", "}", "", "fn main() {}", ""])
    shape = f"⟨4,5,6,{form},[{','.join(plans)}],4,5,{size_r}⟩"
    return "\n".join(lines).encode(), shape


BRANCH = (("pqr", 4, 5, 6), ("qrp", 5, 6, 4))
LOOP = (("prq", 4, 6, 5), ("rpq", 6, 4, 5))
RECUR = (("rqp", 6, 5, 4), ("qpr", 5, 4, 6))


def temps(start, *values):
    return {f"t{start+i}_0": v for i, v in enumerate(values)}


def edit(kind, label, changed_rows, opened, *, values=None, lengths=None, grants=(), flag=True, **opts):
    candidate, shape = fixture(kind, **opts)
    return (label, candidate, shape, changed_rows, "main::fill#" + opened,
            values or {}, lengths or {}, grants, flag)


# Counterexamples bind names from the observed row. Empty exercises two
# successful grants, including the first call's mutable writebacks.
BRANCH_EDITS = (
    edit("Branch", "Oversize", list(range(13, 25)), "s10.bounds.2",
         calls=(BRANCH[0], ("qrp", 6, 6, 4)), grants=("cr8", "t8_0")),
    edit("Branch", "Empty", list(range(15, 25)), "s13.precondition.2",
         calls=(BRANCH[0], ("qrp", 5, 2, 4)), grants=("cr2", "t1_0", "cr8", "t8_0"),
         values={"x0_i": 2, **temps(2, 2, 4, 2, 5, 2, 6), **temps(9, 2, 5, 2, 2, 2, 4)},
         lengths={"cw7_0": 2, "cw7_1": 4}),
)

# The cut permits n = 3 even though the entry contract limits i to 2.
LOOP_EDITS = (
    edit("Loop", "AboveEntry", [5, 6, 21, 22, 23, 24, 25], "s16.precondition.3",
         limit=2, calls=(LOOP[0], ("rpq", 6, 4, 2)), grants=("cr11", "t9_0"),
         values={"x1_n": 3, "t1_0": 2, "x2_n": 2, **temps(10, 2, 6, 2, 4, 2, 2)}),
    edit("Loop", "Underflow", list(range(5, 26)), "s3.overflow.1",
         limit=2, calls=LOOP, delta=2, values={"x1_n": 1}),
)

RECUR_EDITS = (
    edit("Recur", "Stall", list(range(4, 28)), "s15.termination.1",
         calls=RECUR, delta=0, values={"x0_i": 1, "x0_j": 1}),
    edit("Recur", "Size", [25, 26, 27], "s16.postcondition.3",
         calls=RECUR, size_r=7, flag=False),
)

CASES = (
    ("Branch", fixture("Branch", BRANCH), 24,
     "c579caf4af0f56a6c89f80e5f9d9fd8d18096df733377cc4200be33755331328", BRANCH_EDITS),
    ("Loop", fixture("Loop", LOOP, limit=2), 28,
     "1008a0befdf1695b57b8aea28762d332d3a85bcc4fdc4e011e1e39635f32fc7a", LOOP_EDITS),
    ("Recur", fixture("Recur", RECUR), 27,
     "0b47a703a2d81704ee47468e829ace963aeaca666d9d709187b527fd2320c5cb", RECUR_EDITS),
)
