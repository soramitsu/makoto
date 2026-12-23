"""Wide helper calls on both sides of a live read, inside two signed countdowns."""
import json

from chain_cases import generate_cases
from wide_mix import helper, mut


def fixture(sizes, ends, u=2, v=2, low=2, high=3, threshold=20):
    intro = helper(len(sizes)).decode()
    params = ", ".join(f"p{i}: &mut [u8; {n}]" for i, n in enumerate(sizes))

    def args(k):
        return ", ".join(f"&{mut(i)}p{i}[{k}..{end}]" for i, end in enumerate(ends))

    src = intro + f"""fn fill({params}, i: usize, x: u8, j: usize, c: i64)
    uses alloc
    requires i <= {u}
    requires j <= {v}
    requires {low} <= c
    requires c <= {high}
{{
    let mut n0 = i;
    while n0 > 0
        invariant n0 <= {u}
        decreases n0 as int
    {{
        n0 = n0 - 1;
        let mut n1 = j;
        while n1 > 0
            invariant n1 <= {v}
            decreases n1 as int
        {{
            n1 = n1 - 1;
            let a = n0 as i64;
            let b = n1 as i64;
            let d = a - b;
            let h = d + c;
            let k = h as usize;
            let m = c as usize;
            match box_try_new(x) {{
                Some(z) => {{ put({args("k")}, z); }}
                None => {{}}
            }}
            if p1[k] < {threshold} {{
                match box_try_new(x) {{
                    Some(z) => {{ put({args("m")}, z); }}
                    None => {{}}
                }}
            }}
        }}
    }}
}}

fn main() {{}}
"""
    return src.encode(), f"⟨{sizes},{ends},{u},{v},{low},{high},{threshold}⟩"


FOUR = [6, 7, 8, 9]
ENDS = [5, 6, 7, 8]
FIVE = [6, 7, 8, 9, 10]
ROOTS = {f"p{i}": n for i, n in enumerate(FIVE)}


def sample(i, j, c, ends=()):
    a, b = i - 1, j - 1
    k = a - b + c
    values = {"x0_i": i, "x0_j": j, "x0_c": c, "x0_a": a, "x0_b": b, "x0_d": a-b, "x0_h": k}
    for level, n in enumerate((i, j)):
        values.update({f"x0_n{level}": n, f"x1_n{level}": n,
                       f"x2_n{level}": n-1, f"t{2*level+1}_0": n-1})
    if ends:
        values.update({"x0_k": k, "x0_m": c})
        for r, end in enumerate(ends):
            values.update({f"t{5+2*r}_0": k, f"t{6+2*r}_0": end})
    return values


EMPTY = [5, 6, 7, 4]
EDITS = (
    ("Negative", *fixture(FOUR, ENDS, low=0), list(range(5, 44)),
     "main::fill#s14.overflow.1", sample(1, 2, 0), {}, (), True),
    ("Empty", *fixture(FOUR, EMPTY), [10, 11, *range(25, 44)],
     "main::fill#s22.precondition.4", sample(2, 1, 3, EMPTY), {}, ("cr16", "t4_0"), True),
)
CASES = (
    ("Four", fixture(FOUR, ENDS), 43,
     "501ae48adfc3c8ba43c139ea413cf2ac1d664df70310c7623968d3f49a261461", EDITS),
    ("Five", fixture(FIVE, [5, 6, 7, 8, 9], u=3, v=2, low=1, high=2), 50,
     "69eab012ca496b59cb534f4f81b745371a8a01f28988aa5f25cb6a9bb3781cba", ()),
)

MODULES = [f"ObservedWoven{case}" for case, *_ in CASES]
NAMES = [f"Woven.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Woven.Cases.Four.{edit}.{name}" for edit, *_ in EDITS
            for name in ("false_row", "rejected")]
CONTROLS.extend(["Woven.Cases.Four.decode_controls", "Woven.Cases.Four.execution_controls"])


def decode_controls(case, raw):
    from production import tree

    if case != "Four":
        return ""

    def inner(p):
        outer = p["fns"][6]["body"][1]["kind"]["While"]["body"]
        loop = outer[-1]["kind"]["While"]["body"]
        return {item["site"]: item["kind"] for item in loop}

    def second(p):
        branch = inner(p)[26]["If"]["then_block"]
        return branch[-1]["kind"]["Switch"]["arms"][0]["body"]

    op, guard, index, stale, copy = [json.loads(raw) for _ in range(5)]
    inner(op)[12]["Let"]["rv"]["Binary"]["op"] = "Add"
    inner(guard)[24]["Let"]["rv"]["Load"]["local"] = 2
    second(index)[3]["kind"]["RangeCheck"]["lo"]["Copy"] = 18
    second(stale)[4]["kind"]["Call"]["args"][3]["Mut"]["proj"][0]["Range"] = [28, 29]
    second(copy)[4]["kind"]["Call"]["args"][4]["Value"] = {"Copy": 34}
    return f"""
private def added : J := {tree(op)}
private def wrongRoot : J := {tree(guard)}
private def wrongIndex : J := {tree(index)}
private def staleAlias : J := {tree(stale)}
private def copiedBox : J := {tree(copy)}

theorem decode_controls :
    Woven.decode added = none ∧ Woven.decode wrongRoot = none ∧
    Woven.decode wrongIndex = none ∧ Woven.decode staleAlias = none ∧
    Woven.decode copiedBox = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩

private def bytesOf (xs : List Int) := Value.array (xs.map (Value.num .u8))

private def input (x : Int) : Frame
  | 0 => some (bytesOf [10,11,12,13,14,15])
  | 1 => some (bytesOf (List.replicate 7 0))
  | 2 => some (bytesOf (List.replicate 8 0))
  | 3 => some (bytesOf (List.replicate 9 0))
  | 4 => some (.num .usize 2)
  | 5 => some (.num .u8 x)
  | 6 => some (.num .usize 1)
  | 7 => some (.num .i64 2)
  | _ => none

private def observe (x : Int) (oracle : Heap.Oracle) (fuel : Nat) :
    Option (List Value × Nat) := do
  let p ← Schema.decode witness
  let (s,c) ← Woven.replay p program oracle fuel (input x) 0
  guard ((s 20).isNone && (s 21).isNone && (s 33).isNone && (s 34).isNone)
  return ([← s 0,← s 1,← s 2,← s 3],c)

private def expected (x y a b : Int) (calls : Nat) :=
  some ([[10,11,12,13,14,15],[0,0,x,y,0,0,0],[0,0,a,b,0,0,0,0],
    [0,0,a,b,0,0,0,0,0]].map bytesOf,calls)

-- The first visit targets 3 and the second targets 2. A grant only
-- on draw 1 writes p1[2] inside the guarded arm. That write suppresses
-- the next guarded arm, even though the next first call is refused.
theorem execution_controls :
    observe 99 (fun _ => true) 3 = expected 99 99 12 13 2 ∧
    observe 99 (fun _ => false) 3 = expected 0 0 0 0 4 ∧
    observe 99 (fun j => j == 1) 3 = expected 99 0 12 0 3 ∧
    observe 7 (fun _ => true) 3 = expected 7 7 12 13 4 ∧
    observe 99 (fun _ => true) 2 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "Woven", CASES, ROOTS,
                   signed=True, decode_controls=decode_controls)
