"""Byte snapshots through a countdown with two mutable loans and a moved box."""

import json

from chain_cases import generate_cases
from forest_inputs import temps


ROOTS = {"p0": 8, "p1": 9, "p2": 10}


def fixture(root, offset, threshold=25):
    src = f"""fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{{
    a[0] = b[0];
    c[0] = *z;
}}

fn fill(p0: &mut [u8; 8], p1: &mut [u8; 9], p2: &mut [u8; 10], i: usize, x: u8, j: usize)
    uses alloc
    requires i <= 3
    requires j <= 4
    requires p{root}[i + {offset}] < 20
    ensures p{root}[i + {offset}] < {threshold}
{{
    let mut n0 = j;
    while n0 > 0
        invariant n0 <= 4
        invariant p{root}[i + {offset}] == old(p{root})[i + {offset}]
        decreases n0 as int
    {{
        n0 = n0 - 1;
        match box_try_new(x) {{
            Some(z) => {{
                put(&mut p0[i + 1..i + 3], &p1[i + 0..i + 2], &mut p2[i + 2..i + 5], z);
            }}
            None => {{}}
        }}
    }}
}}

fn main() {{}}

""".encode()
    watched = str(root == 2).lower()
    return src, f"⟨8,9,10,3,4,4,1,3,0,2,2,5,{watched},{offset},20,{threshold}⟩"


# The first grant at i = 0 can copy 25 from the shared array to p0[1]
# and must place the boxed zero into p2[2]. All cut facts hold before
# the step. Each overlap breaks just the second invariant's preservation.
AT_ONE = {"x0_j": 1, "x0_n0": 1, "x1_n0": 1, **temps(3, 1, 3, 1, 3, 0, 2, 0, 2, 2, 5, 2, 5)}
GRANT = (AT_ONE, {"cw16_0": 2, "cw16_1": 3}, ("cr5", "t2_0"), True)
CHANGED = list(range(4, 34))
BAD = "main::fill#s1.invariant_preserved.2"
CASES = (
    ("Left", fixture(0, 0), 33,
     "5711c7313a708ffa05a61e615e7f1c57919d407d766ca01d1f83ef7e147551b6",
     (("Hit", *fixture(0, 1), CHANGED, BAD, *GRANT),
      ("Tight", *fixture(0, 0, 17), [33], "main::fill#s17.postcondition.1", {}, {}, (), False))),
    ("Right", fixture(2, 5), 33,
     "955466b017ad54b546dbb61b50f3ebe42ceee7fe8f985d417f0261f3406365c3",
     (("Box", *fixture(2, 2), CHANGED, BAD, *GRANT),)),
)

AFTER_BOX = [17, 17, 0] + [17] * 7
AFTER_COPY = [17, 25] + [17] * 6
BOXED = {"x2_p2": AFTER_BOX, "x3_p2": AFTER_BOX, "cw16_1": [0, 17, 17]}
ARRAYS = {
    ("Left", "Hit"): {**BOXED, "x0_p1": [25] + [17] * 8, "cw16_0": [25, 17],
                      "x2_p0": AFTER_COPY, "x3_p0": AFTER_COPY},
    ("Right", "Box"): BOXED,
}
MODULES = [f"ObservedFrameLoop{case}" for case, *_ in CASES]
NAMES = [f"FrameLoop.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"FrameLoop.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]
CONTROLS.append("FrameLoop.Cases.Left.decode_controls")


def decode_controls(case, raw):
    from production import tree

    if case != "Left":
        return ""

    def invariant(program):
        loop = program["fns"][6]["body"][1]["kind"]["While"]
        return loop["invariants"][1]["prop"]["kind"]["Binary"]

    current, shifted, counter, missing, stale = [json.loads(raw) for _ in range(5)]
    invariant(current)[2] = invariant(current)[1]
    invariant(shifted)[2]["kind"]["SeqIndex"][1]["kind"]["Binary"][2]["kind"]["Int"] = "1"
    invariant(counter)[1]["kind"]["SeqIndex"][1]["kind"]["Binary"][1]["kind"]["Lift"]["kind"]["Local"] = 6
    missing["fns"][6]["body"][1]["kind"]["While"]["invariants"].pop()
    arm = stale["fns"][6]["body"][1]["kind"]["While"]["body"][3]["kind"]["Switch"]["arms"][0]
    arm["body"][9]["kind"]["Call"]["args"][2]["Mut"]["proj"][0]["Range"][0] = 17
    return f"""
private def current : J := {tree(current)}
private def shifted : J := {tree(shifted)}
private def counter : J := {tree(counter)}
private def missing : J := {tree(missing)}
private def stale : J := {tree(stale)}

theorem decode_controls :
    FrameLoop.decode current = none ∧ FrameLoop.decode shifted = none ∧
    FrameLoop.decode counter = none ∧ FrameLoop.decode missing = none ∧
    FrameLoop.decode stale = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "FrameLoop", CASES, ROOTS,
                   byte=17, arrays=ARRAYS, decode_controls=decode_controls)
