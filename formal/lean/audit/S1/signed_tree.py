"""Arbitrary-depth checked signed arithmetic with independently selected slice endpoints."""

import json
from chain_cases import generate_cases, probes

ROOTS = {"p0": 11, "p1": 13, "p2": 15}
OPS = (("count", 0), ("count", 1), ("count", 2), ("mul", 4, 0), ("add", 7, 1),
       ("sub", 1, 5), ("add", 5, 2))
ENDS = (8, 2, 9, 10, 6, 3)
PRODUCTS = (("count", 0), ("count", 1), ("count", 2), ("count", 3),
            ("mul", 4, 5), ("mul", 6, 7), ("add", 8, 9), ("add", 9, 2),
            ("sub", 1, 6), ("add", 8, 3), ("add", 7, 1), ("sub", 3, 4))
QUOTIENT = (("count", 0), ("count", 1), ("add", 4, 1), ("div", 0, 6), ("rem", 0, 6),
            ("add", 7, 2), ("add", 8, 2))
NEGATIVE_DIVISOR = (("count", 0), ("count", 1), ("sub", 4, 1), ("div", 0, 6),
                    ("rem", 0, 6), ("add", 8, 2))


def fixture(*, factors=((-1, 1), (2, 2), (5, 5), (9, 9)), ends=ENDS, loops=(False, True, False),
            ops=OPS, u=2, v=2):
    params = ", ".join(f"c{i}: i64" for i in range(len(factors)))
    arrays = ", ".join(f"{name}: &mut [u8; {n}]" for name, n in ROOTS.items())
    limits = "\n".join(f"    requires {lo} <= c{i}\n    requires c{i} <= {hi}"
                       for i, (lo, hi) in enumerate(factors))
    body = []
    indent = "    "
    for i, flag in enumerate(loops):
        seed = "j" if flag else "i"
        limit = v if flag else u
        body.extend(indent + line for line in (
            f"let mut n{i} = {seed};", f"while n{i} > 0", f"    invariant n{i} <= {limit}",
            f"    decreases n{i} as int", "{", f"    n{i} = n{i} - 1;"))
        indent += "    "

    def val(k):
        return f"c{k}" if k < len(factors) else f"a{k-len(factors)}"

    for i, (op, x, *y) in enumerate(ops):
        if op == "count":
            text = f"n{x} as i64"
        else:
            symbol = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%"}[op]
            text = f"{val(x)} {symbol} {val(y[0])}"
        body.append(indent + f"let a{i} = {text};")
    for i, x in enumerate(ends):
        body.append(indent + f"let k{i} = {val(x)} as usize;")
    body.extend(indent + line for line in (
        "match box_try_new(x) {", "    Some(z) => {",
        "        put(&mut p0[k0..k1], &p1[k2..k3], &mut p2[k4..k5], z);",
        "    }", "    None => {}", "}"))
    for _ in loops:
        indent = indent[:-4]
        body.append(indent + "}")
    code = "\n".join(body)
    src = f"""fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{{
    a[0] = b[0];
    c[0] = *z;
}}

fn fill({arrays}, i: usize, x: u8, j: usize, {params})
    uses alloc
    requires i <= {u}
    requires j <= {v}
{limits}
{{
{code}
}}

fn main() {{}}
""".encode()
    bounds = ", ".join(f"⟨{lo},{hi}⟩" for lo, hi in factors)
    refs = ",".join(f".{op} " + " ".join(map(str, args)) for op, *args in ops)
    dst = ",".join(map(str, ends))
    depths = ",".join(str(b).lower() for b in loops)
    sizes = ",".join(map(str, ROOTS.values()))
    return src, f"⟨{sizes},{u},{v},[{depths}],[{bounds}],[{refs}],⟨{dst}⟩⟩"


def sample(factor, *, upper=9, casts=False, aliases=0):
    # All countdowns are on the first iteration with pre-decrement count two.
    ints = {"x0_i": 2, "x0_j": 2, "x0_c0": factor, "x0_c1": 2, "x0_c2": 5, "x0_c3": upper}
    for j in range(3):
        ints.update({f"x0_n{j}": 2, f"x1_n{j}": 2, f"x2_n{j}": 1, f"t{2*j+1}_0": 1})
    values = [1, 1, 1, factor, factor+2, 1, 6]
    ints.update({f"x0_a{j}": a for j, a in enumerate(values)})
    if casts:
        ends = [factor+2, 5, 1, 6, 1, upper]
        ints.update({f"x0_k{j}": a for j, a in enumerate(ends)})
        ints.update({f"t{7+j}_0": a for j, a in enumerate(ends[:aliases])})
    return ints


def twin(a, b, c, d):
    # Independent operands isolate each domain row from downstream conversions.
    return fixture(factors=tuple((x, x) for x in (a, b, c, d, 10)), loops=(False,),
                   ops=(("count", 0), ("div", 0, 1), ("rem", 2, 3)), ends=(5, 4, 5, 4, 5, 4))


def domain_sample(a, b, c, d, *, quotient=None):
    ints = {"x0_i": 2, "x0_j": 2, "x0_n0": 2, "x1_n0": 2, "x2_n0": 1, "t1_0": 1, "x0_a0": 1}
    ints.update({f"x0_c{i}": n for i, n in enumerate((a, b, c, d, 10))})
    if quotient is not None:
        ints["x0_a1"] = quotient
    return ints


MIN = -(1 << 63)
DIV = "main::fill#s6.div_zero.1"
REM = "main::fill#s7.div_zero.1"
DOMAIN_CHANGES = list(range(4, 26))
DOMAIN_EDITS = (
    ("Zero", *twin(-7, 0, -7, 0), DOMAIN_CHANGES, (DIV, REM),
     (domain_sample(-7, 0, -7, 0), domain_sample(-7, 0, -7, 0, quotient=0)), {}, (), True),
    ("DivEdge", *twin(MIN, -1, -7, 2), DOMAIN_CHANGES, DIV,
     domain_sample(MIN, -1, -7, 2), {}, (), True),
    ("RemEdge", *twin(-7, 2, MIN, -1), DOMAIN_CHANGES, REM,
     domain_sample(-7, 2, MIN, -1, quotient=-3), {}, (), True),
)

CHANGES = list(range(4, 38))
EDITS = (
    ("Negative", *fixture(factors=((-3, 1), (2, 2), (5, 5), (9, 9))), CHANGES,
     "main::fill#s22.overflow.1", sample(-3), {}, (), True),
    ("Overlong", *fixture(factors=((-1, 1), (2, 2), (5, 5), (9, 16))), CHANGES,
     "main::fill#s32.bounds.2", sample(1, upper=16, casts=True, aliases=4),
     {}, ("cr28", "t6_0"), True),
    ("Empty", *fixture(factors=((-1, 1), (2, 2), (5, 5), (1, 9))), CHANGES,
     "main::fill#s33.precondition.3", sample(1, upper=1, casts=True, aliases=6),
     {}, ("cr28", "t6_0"), True),
)
CASES = (
    ("Deep", fixture(), 37,
     "ee721bacbd1073a06883ead810288358577330a0e83119abe0bbd3519dbd3f01", EDITS),
    ("Products", fixture(loops=(False, True, True, False), ops=PRODUCTS, ends=(10, 11, 12, 13, 14, 15)),
     46, "441761b4a46dc1b6d4152ea7b8733d680093b2ab71afb1648b4a1353b33a2ce4", ()),
    ("Quotient", fixture(loops=(False, True), ops=QUOTIENT, ends=(9, 3, 10, 3, 5, 3),
                         factors=((-7, -5), (2, 2), (6, 6), (10, 10))),
     33, "6c8406cea87ee9422521e0d215b9eca0186d17726314f3e8e20c2b894bf88060", ()),
    ("NegativeDivisor", fixture(loops=(False, True), ops=NEGATIVE_DIVISOR, ends=(7, 3, 9, 3, 5, 3),
                                factors=((-7, -5), (2, 2), (6, 6), (10, 10))),
     32, "d0b569c6b8e4b68a2c7f91eec2d5b8089a07a467c8d00108d3ef29636e07116a", ()),
    ("Twin", twin(-7, 2, -7, 2), 25,
     "f1d0ac6044ae7387d54f52b5fca837da9bfffbcfeb269a0a06f6b283f3b812c3", DOMAIN_EDITS),
)
MODULES = [f"ObservedSignedTree{case}" for case, *_ in CASES]
NAMES = [f"SignedTree.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [".".join(filter(None, ("SignedTree.Cases", case, edit, scope, name)))
            for case, _, _, _, edits in CASES for edit, _, _, _, failed, values, *_ in edits
            for scope, _, _ in probes(failed, values) for name in ("false_row", "rejected")]
CONTROLS.extend(f"SignedTree.Cases.{case}.decode_controls" for case in ("Deep", "Twin"))


def decode_controls(case, raw):
    from production import tree

    if case == "Twin":
        def binary(program, i):
            body = program["fns"][6]["body"][1]["kind"]["While"]["body"]
            return body[i]["kind"]["Let"]["rv"]["Binary"]

        unsupported, moved, future = [json.loads(raw) for _ in range(3)]
        binary(unsupported, 3)["op"] = "BitAnd"
        binary(moved, 3)["rhs"] = {"Move": 7}
        binary(future, 4)["lhs"] = {"Copy": 16}
        return f"""
private def unsupported : J := {tree(unsupported)}
private def moved : J := {tree(moved)}
private def future : J := {tree(future)}

theorem decode_controls :
    SignedTree.decode unsupported = none ∧ SignedTree.decode moved = none ∧
    SignedTree.decode future = none :=
  ⟨by core_refl,by core_refl,by core_refl⟩
"""

    if case != "Deep":
        return ""

    def inner(program):
        outer = program["fns"][6]["body"][1]["kind"]["While"]["body"]
        middle = outer[3]["kind"]["While"]["body"]
        return middle[3]["kind"]["While"]["body"]

    wrapping, stale, forward, cast, alias = [json.loads(raw) for _ in range(5)]
    inner(wrapping)[9]["kind"]["Let"]["rv"]["Cast"]["wrapping"] = True
    inner(stale)[2]["kind"]["Let"]["rv"]["Cast"]["arg"]["Copy"] = 11
    inner(forward)[5]["kind"]["Let"]["rv"]["Binary"]["lhs"]["Copy"] = 23
    inner(cast)[9]["kind"]["Let"]["rv"]["Cast"]["arg"]["Copy"] = 26
    arm = inner(alias)[16]["kind"]["Switch"]["arms"][0]["body"]
    arm[-1]["kind"]["Call"]["args"][2]["Mut"]["proj"][0]["Range"][1] = 35
    return f"""
private def wrapping : J := {tree(wrapping)}
private def stale : J := {tree(stale)}
private def forward : J := {tree(forward)}
private def cast : J := {tree(cast)}
private def alias : J := {tree(alias)}

theorem decode_controls :
    SignedTree.decode wrapping = none ∧ SignedTree.decode stale = none ∧
    SignedTree.decode forward = none ∧ SignedTree.decode cast = none ∧
    SignedTree.decode alias = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "SignedTree", CASES, ROOTS,
                   signed=True, decode_controls=decode_controls)
