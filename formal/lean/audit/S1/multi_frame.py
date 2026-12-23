"""Two function-entry snapshots across nested countdowns with a changing slice base."""

import json

from chain_cases import generate_cases
from forest_inputs import temps


ROOTS = {"p0": 14, "p1": 15, "p2": 16}


def fixture(left, right, first=25, second=35):
    src = f"""fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{{
    a[0] = b[0];
    c[0] = *z;
}}

fn fill(p0: &mut [u8; 14], p1: &mut [u8; 15], p2: &mut [u8; 16], i: usize, x: u8, j: usize)
    uses alloc
    requires i <= 3
    requires j <= 4
    requires p0[i + {left}] < 20
    requires p2[i + {right}] < 30
    ensures p0[i + {left}] < {first}
    ensures p2[i + {right}] < {second}
{{
    let mut n0 = j;
    while n0 > 0
        invariant n0 <= 4
        invariant p0[i + {left}] == old(p0)[i + {left}]
        invariant p2[i + {right}] == old(p2)[i + {right}]
        decreases n0 as int
    {{
        n0 = n0 - 1;
        let mut n1 = j;
        while n1 > 0
            invariant n1 <= 4
            invariant p0[i + {left}] == old(p0)[i + {left}]
            invariant p2[i + {right}] == old(p2)[i + {right}]
            decreases n1 as int
        {{
            n1 = n1 - 1;
            let offset = i + n0;
            let idx = offset + n1;
            match box_try_new(x) {{
                Some(z) => {{
                    put(&mut p0[idx + 1..idx + 3], &p1[idx + 0..idx + 2], &mut p2[idx + 2..idx + 5], z);
                }}
                None => {{}}
            }}
        }}
    }}
}}

fn main() {{}}

""".encode()
    return src, f"⟨14,15,16,3,4,4,4,1,3,0,2,2,5,{left},{right},20,30,{first},{second}⟩"


# With i = 0, j = 4, the first grant reaches idx = 3 + 3. Copy 25
# from p1[6] to p0[7] and move the boxed zero to p2[8]. The remaining
# cells, including both snapshots at the preceding cuts, contain 17.
COUNTERS = {
    "x0_j": 4, "x0_n0": 4, "x1_n0": 4, "t1_0": 3, "x2_n0": 3,
    "x0_n1": 4, "x1_n1": 4, "t3_0": 3, "x2_n1": 3,
    "x0_offset": 3, "x0_idx": 6,
    **temps(5, 7, 9, 7, 9, 6, 8, 6, 8, 8, 11, 8, 11),
}
GRANT = (COUNTERS, {"cw23_0": 2, "cw23_1": 3}, ("cr12", "t4_0"), True)
EXIT = ({}, {}, (), False)
CASES = (
    ("First", fixture(0, 11), 66,
     "b906273b5875d154eaba8a17cc8983203d7e6b6fd0bfa1817c8d24d3af91b0fc",
     (("Copy", *fixture(7, 11), list(range(4, 67)), "main::fill#s6.invariant_preserved.2", *GRANT),
      ("Tight", *fixture(0, 11, first=17), [7, 65], "main::fill#s24.postcondition.1", *EXIT))),
    ("Second", fixture(9, 0), 66,
     "d88eced665cc1252edb759da10c24ea8861425d2fb2f44300780a1eb7dfd2c61",
     (("Box", *fixture(9, 8), list(range(5, 67)), "main::fill#s6.invariant_preserved.3", *GRANT),
      ("Tight", *fixture(9, 0, second=17), [66], "main::fill#s24.postcondition.2", *EXIT))),
)

AFTER_COPY = [17] * 7 + [25] + [17] * 6
AFTER_BOX = [17] * 8 + [0] + [17] * 7
WRITES = {
    "x0_p1": [17] * 6 + [25] + [17] * 8,
    "cw23_0": [25, 17], "x3_p0": AFTER_COPY, "x4_p0": AFTER_COPY,
    "cw23_1": [0, 17, 17], "x3_p2": AFTER_BOX, "x4_p2": AFTER_BOX,
}
ARRAYS = {("First", "Copy"): WRITES, ("Second", "Box"): WRITES}
MODULES = [f"ObservedMultiFrame{case}" for case, *_ in CASES]
NAMES = [f"MultiFrame.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"MultiFrame.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]
CONTROLS += [f"MultiFrame.Cases.{case}.decode_controls" for case, *_ in CASES]


def decode_controls(case, raw):
    from production import tree

    def loop(program):
        outer = program["fns"][6]["body"][1]["kind"]["While"]
        return outer if case == "First" else outer["body"][3]["kind"]["While"]

    def pair(program):
        return loop(program)["invariants"][1 if case == "First" else 2]["prop"]["kind"]["Binary"]

    current, missing, shifted, stale = [json.loads(raw) for _ in range(4)]
    pair(current)[2] = pair(current)[1]
    loop(missing)["invariants"].pop(1 if case == "First" else 2)
    pair(shifted)[2]["kind"]["SeqIndex"][1]["kind"]["Binary"][2]["kind"]["Int"] = "1"
    if case == "First":
        loop(stale)["body"][2]["kind"]["Let"]["rv"]["Use"]["Copy"] = 6
    else:
        loop(stale)["body"][3]["kind"]["Let"]["rv"]["Binary"]["rhs"]["Copy"] = 6
    return f"""
private def current : J := {tree(current)}
private def missing : J := {tree(missing)}
private def shifted : J := {tree(shifted)}
private def stale : J := {tree(stale)}

theorem decode_controls :
    MultiFrame.decode current = none ∧ MultiFrame.decode missing = none ∧
    MultiFrame.decode shifted = none ∧ MultiFrame.decode stale = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "MultiFrame", CASES, ROOTS,
                   byte=17, arrays=ARRAYS, decode_controls=decode_controls)
