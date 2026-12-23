"""Mixed calls with repeated roots and independently bounded lower endpoints."""

from chain_cases import generate_cases
from wide_mix import helper, mut


def fixture(sizes, loans):
    n = len(loans)
    roots = ", ".join(f"p{j}: &mut [u8; {size}]" for j, size in enumerate(sizes))
    indices = ", ".join(f"i{j}: usize" for j in range(n))
    requires = "\n".join(f"    requires {lo} <= i{j}\n    requires i{j} <= {cap}"
                         for j, (_, lo, cap, _) in enumerate(loans))
    args = ", ".join(f"&{mut(j)}p{r}[i{j}..{end}]"
                     for j, (r, _, _, end) in enumerate(loans))
    src = helper(n) + f"""fn fill({roots}, {indices}, x: u8)
    uses alloc
{requires}
{{
    match box_try_new(x) {{
        Some(z) => {{ put({args}, z); }}
        None => {{}}
    }}
}}

fn main() {{}}
""".encode()
    args_repr = ",".join(f"⟨{r},{lo},{cap},{end}⟩" for r, lo, cap, end in loans)
    return src, f"⟨{sizes},[{args_repr}]⟩"


SIZES = [8, 8, 6, 7]
FOUR = [(0, 0, 1, 3), (1, 0, 1, 3), (1, 3, 4, 7), (2, 0, 1, 3)]
SEVEN = [(0, 0, 1, 3), (1, 4, 5, 7), (0, 3, 4, 6), (2, 0, 1, 3),
         (1, 0, 1, 4), (3, 1, 2, 5), (0, 6, 7, 8)]
ROOTS = {f"p{i}": n for i, n in enumerate(SIZES)}
GRANTED = ("cr0", "t0_0")


def overlap(name, loans, i, lo, row):
    r, _, cap, hi = loans[i]
    edited = loans[:i] + [(r, lo, cap, hi)] + loans[i+1:]
    n = len(loans)
    roots = [arg[0] for arg in loans]
    sizes = SIZES[:max(roots)+1]
    pairs = sum(roots[:j].count(r) for j, r in enumerate(roots))
    values = {}
    for j, (_, start, _, end) in enumerate(edited):
        values[f"x0_i{j}"] = start
        values[f"t{2*j+1}_0"] = start
        values[f"t{2*j+2}_0"] = end
    return (name, *fixture(sizes, edited), list(range(n+1, 4*n+pairs+1)),
            f"main::fill#s{n+2}.disjoint.{row}", values, {}, GRANTED, False)


CASES = (
    ("Four", fixture(SIZES[:3], FOUR), 17,
     "47fab6bcfde194a7d16d121f9cedbe8860c9f950f4ef8005c4a9ef4ec58772a2",
     (overlap("Adjacent", FOUR, 2, 2, 1),)),
    ("Seven", fixture(SIZES, SEVEN), 32,
     "433689daee2fbfd1e174d0980a3b9cc22bb2452e71a0586e5bdbec200f5638d1",
     (overlap("Donor", SEVEN, 2, 2, 1), overlap("Tail", SEVEN, 6, 5, 4))),
)

MODULES = [f"ObservedScatterMix{case}" for case, *_ in CASES]
NAMES = [f"ScatterMix.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"ScatterMix.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]
CONTROLS.extend(["ScatterMix.Cases.Four.decode_controls", "ScatterMix.Cases.Four.execution_controls"])


def decode_controls(case, raw):
    import json
    from production import tree

    if case != "Four":
        return ""

    def args(program):
        arm = program["fns"][6]["body"][1]["kind"]["Switch"]["arms"][0]["body"]
        return arm[-1]["kind"]["Call"]["args"]

    alias, stale, mode, copy, wrong = [json.loads(raw) for _ in range(5)]
    args(alias)[2]["Mut"]["local"] = 2
    args(stale)[2]["Mut"]["proj"][0]["Range"][0] = 12
    args(mode)[2] = {"Shared": args(mode)[2]["Mut"]}
    args(copy)[4]["Value"] = {"Copy": 9}
    wrong["fns"][5]["body"][8]["kind"]["Assign"]["src"]["Copy"] = 8
    return f"""
private def changedRoot : J := {tree(alias)}
private def staleSlot : J := {tree(stale)}
private def changedMode : J := {tree(mode)}
private def copiedBox : J := {tree(copy)}
private def wrongByte : J := {tree(wrong)}

theorem decode_controls :
    ScatterMix.decode changedRoot = none ∧ ScatterMix.decode staleSlot = none ∧
    ScatterMix.decode changedMode = none ∧ ScatterMix.decode copiedBox = none ∧
    ScatterMix.decode wrongByte = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩

private def bytesOf (xs : List Int) := Value.array (xs.map (Value.num .u8))

private def input (k : Nat) : Frame
  | 0 => some (bytesOf [10,11,12,13,14,15,16,17])
  | 1 => some (bytesOf [20,21,22,23,24,25,26,27])
  | 2 => some (bytesOf [30,31,32,33,34,35])
  | 3 => some (.num .usize 1)
  | 4 => some (.num .usize 0)
  | 5 => some (.num .usize k)
  | 6 => some (.num .usize 1)
  | 7 => some (.num .u8 99)
  | _ => none

private def observe (k : Nat) (yes : Bool) : Option (List Value × Nat) := do
  let p ← Schema.decode witness
  let (t,c) ← ScatterMix.replay p (fun _ => yes) (input k) 7
  guard ((t 8).isNone && (t 9).isNone)
  return ([← t 0,← t 1,← t 2],c)

private def originalArrays := some (([[10,11,12,13,14,15,16,17],[20,21,22,23,24,25,26,27],
  [30,31,32,33,34,35]] : List (List Int)).map bytesOf,8)

-- Both p1 changes must survive restoration. With k = 2 the ranges
-- overlap even though all lengths are positive and in bounds.
theorem execution_controls :
    observe 3 true = some ([[10,11,12,13,14,15,16,17],[99,21,22,11,24,25,26,27],
      [30,11,32,33,34,35]].map bytesOf,8) ∧
    observe 3 false = originalArrays ∧ observe 2 true = none ∧ observe 2 false = originalArrays :=
  ⟨rfl,rfl,rfl,rfl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "ScatterMix", CASES, ROOTS,
                   decode_controls=decode_controls)
