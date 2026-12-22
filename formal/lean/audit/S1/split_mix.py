"""Nested mixed calls with separate signed endpoints for each loan."""

import json

from chain_cases import generate_cases, probes
from forest_inputs import temps


ROOTS = {"p0": 11, "p1": 13, "p2": 15}
DOMAINS = {"a": (0, 1), "b": (2, 4),
           "d": (3, 4), "e": (5, 8),
           "f": (6, 7), "g": (8, 10)}


def fixture(u=3, v=4, **changed):
    domains = {**DOMAINS, **changed}
    params = ", ".join(f"{name}: i64" for name in domains)
    arrays = ", ".join(f"{name}: &mut [u8; {n}]" for name, n in ROOTS.items())
    limits = "\n".join(f"    requires {lo} <= {p}\n    requires {p} <= {hi}"
                       for p, (lo, hi) in domains.items())
    casts = "\n".join(f"    let {p}{p} = {p} as usize;" for p in domains)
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
{casts}
    let mut n = i;
    while n > 0
        invariant n <= {u}
        decreases n as int
    {{
        n = n - 1;
        let mut m = j;
        while m > 0
            invariant m <= {v}
            decreases m as int
        {{
            m = m - 1;
            let k = n + m;
            match box_try_new(x) {{
                Some(z) => {{
                    put(&mut p0[k + aa..k + bb], &p1[k + dd..k + ee], &mut p2[k + ff..k + gg], z);
                }}
                None => {{}}
            }}
        }}
    }}
}}

fn main() {{}}
""".encode()
    bounds = ", ".join(f"⟨{lo},{hi}⟩" for lo, hi in domains.values())
    sizes = ",".join(map(str, ROOTS.values()))
    return src, f"⟨{sizes},{u},{v},{bounds}⟩"


def casts(**values):
    inputs = {"a": 1, "b": 2, "d": 4, "e": 5, "f": 7, "g": 8, **values}
    return {f"x0_{key*i}": v for key, v in inputs.items() for i in (1, 2)
            if i == 1 or key != "g"}


def sample(checking=None, **args):
    # Both countdowns are on their first iteration. The sum is 2 + 3.
    # Only the additions preceding this check have been bound.
    values = casts(**args)
    indices = [values[f"x0_{key}"] + 5 for key in DOMAINS]
    slots = [v for i in range(0, 6, 2) for v in indices[i:i+2] * 2]
    if checking is not None:
        slots = slots[:4*checking-2]
    return {**values, "x0_gg": values["x0_g"], "x0_i": 3, "x0_n": 3, "x1_n": 3,
            "t1_0": 2, "x2_n": 2, "x0_j": 4, "x0_m": 4, "x1_m": 4,
            "t3_0": 3, "x2_m": 3, "x0_k": 5, **temps(5, *slots)}


CHANGES = list(range(4, 34))
GRANTED = ("cr17", "t4_0")
EMPTY = tuple(f"main::fill#s28.precondition.{j}" for j in (1, 2, 3))
LONG = tuple(f"main::fill#s{j}.bounds.2" for j in (21, 24, 27))
EDITS = (
    ("Empty", *fixture(a=(0, 2), d=(3, 5), f=(6, 8)), CHANGES, EMPTY,
     (sample(a=2), sample(d=5), sample(f=8)), {}, GRANTED, True),
    ("Long", *fixture(b=(2, 7), e=(5, 9), g=(8, 11)), CHANGES, LONG,
     (sample(1, b=7), sample(2, e=9), sample(3, g=11)), {}, GRANTED, True),
)

# With no outer iteration a window beyond the array cannot be used.
# The signed conversions still execute before testing the outer guard.
SKIPPED = (
    ("Negative", *fixture(u=0, g=(-1, 17)), CHANGES, "main::fill#s5.overflow.1",
     casts(g=-1), {}, (), False),
)
CASES = (
    ("Nested", fixture(), 33,
     "6d9b85228ed3e87b78336dec33465202084202d50d160260dbb1751cbba346ca", EDITS),
    ("Skipped", fixture(u=0, g=(16, 17)), 33,
     "9c0d7bf6472c199d0d15409e24ad0b7fca7e0882c1c634a8610c1a0eb8f82a32", SKIPPED),
)

MODULES = [f"ObservedSplitMix{case}" for case, *_ in CASES]
NAMES = [f"SplitMix.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [".".join(filter(None, ("SplitMix.Cases", case, edit, scope, name)))
            for case, _, _, _, edits in CASES
            for edit, _, _, _, failed, values, *_ in edits
            for scope, _, _ in probes(failed, values)
            for name in ("false_row", "rejected")]
CONTROLS.append("SplitMix.Cases.Nested.decode_controls")


def decode_controls(case, raw):
    from production import tree

    if case != "Nested":
        return ""

    def inner(program):
        outer = program["fns"][6]["body"][7]["kind"]["While"]["body"]
        return outer[3]["kind"]["While"]["body"]

    def arm(program):
        return inner(program)[4]["kind"]["Switch"]["arms"][0]["body"]

    wrapping, doubled, repeated, reused, stale = [json.loads(raw) for _ in range(5)]
    wrapping["fns"][6]["body"][5]["kind"]["Let"]["rv"]["Cast"]["wrapping"] = True
    inner(doubled)[2]["kind"]["Let"]["rv"]["Binary"]["rhs"]["Copy"] = 18
    arm(repeated)[4]["kind"]["Let"]["rv"]["Binary"]["rhs"]["Copy"] = 13
    arm(reused)[6]["kind"]["Let"]["rv"]["Binary"]["rhs"]["Copy"] = 14
    arm(stale)[9]["kind"]["Call"]["args"][2]["Mut"]["proj"][0]["Range"][1] = 34
    return f"""
private def wrapping : J := {tree(wrapping)}
private def doubled : J := {tree(doubled)}
private def repeated : J := {tree(repeated)}
private def reused : J := {tree(reused)}
private def stale : J := {tree(stale)}

theorem decode_controls :
    SplitMix.decode wrapping = none ∧ SplitMix.decode doubled = none ∧
    SplitMix.decode repeated = none ∧ SplitMix.decode reused = none ∧
    SplitMix.decode stale = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "SplitMix", CASES, ROOTS,
                   signed=True, decode_controls=decode_controls)
