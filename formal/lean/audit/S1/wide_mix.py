"""Mixed calls with any number of disjoint array roots and a moved box."""

from chain_cases import generate_cases


def mut(j):
    return "mut " if j else ""


def helper(n):
    params = ", ".join(f"d{j}: &{mut(j)}[u8]" for j in range(n))
    requires = "\n".join(f"    requires d{j}.len() > 0" for j in range(n))
    stores = "\n".join(f"    d{j}[0] = y;" for j in range(2, n))
    return f"""fn put({params}, z: Box<u8>)
{requires}
{{
    let y = d0[0];
    d1[0] = *z;
{stores}
}}

""".encode()


def fixture(sizes, ends, limit):
    roots = ", ".join(f"p{j}: &mut [u8; {size}]" for j, size in enumerate(sizes))
    args = ", ".join(f"&{mut(j)}p{j}[i..{end}]" for j, end in enumerate(ends))
    src = helper(len(sizes)) + f"""fn fill({roots}, i: usize, x: u8)
    uses alloc
    requires i <= {limit}
{{
    match box_try_new(x) {{
        Some(z) => {{ put({args}, z); }}
        None => {{}}
    }}
}}

fn main() {{}}
""".encode()
    return src, f"⟨{sizes},{ends},{limit}⟩"


FOUR = [4, 5, 6, 7]
SEVEN = [4, 5, 6, 7, 8, 9, 10]
ROOTS = {f"p{i}": n for i, n in enumerate(SEVEN)}
GRANTED = ("cr0", "t0_0")


def sample(*ends):
    return {"x0_i": 2, **{f"t{i+1}_0": v for i, v in
                           enumerate(value for end in ends for value in (2, end))}}


# The last loan can fail even when every previous range was valid.
EDITS = (
    ("Empty", *fixture(FOUR, [3, 4, 5, 2], 2), list(range(11, 17)),
     "main::fill#s6.precondition.4", sample(3, 4, 5, 2), {}, GRANTED, False),
    ("Long", *fixture(FOUR, [3, 4, 5, 8], 2), list(range(11, 17)),
     "main::fill#s5.bounds.2", sample(3, 4, 5), {}, GRANTED, False),
)
LAST = (
    ("Tail", *fixture(SEVEN, [3, 4, 5, 6, 7, 8, 2], 2), list(range(20, 29)),
     "main::fill#s9.precondition.7", sample(3, 4, 5, 6, 7, 8, 2), {}, GRANTED, False),
)
CASES = (
    ("Four", fixture(FOUR, [3, 4, 5, 6], 2), 16,
     "f9ef19b5f14d8c8261ea765b61e01f4e8cf8119b9a203155a0d4f12e2a1a2355", EDITS),
    ("Seven", fixture(SEVEN, [3, 4, 5, 6, 7, 8, 9], 2), 28,
     "00be81a59680180049aada385353759442a121dbb054688ac5a5a610e8288603", LAST),
)

MODULES = [f"ObservedWideMix{case}" for case, *_ in CASES]
NAMES = [f"WideMix.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"WideMix.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]
CONTROLS.extend(["WideMix.Cases.Four.decode_controls", "WideMix.Cases.Four.execution_controls"])


def decode_controls(case, raw):
    import json
    from production import tree

    if case != "Four":
        return ""

    def args(program):
        arm = program["fns"][6]["body"][1]["kind"]["Switch"]["arms"][0]["body"]
        return arm[-1]["kind"]["Call"]["args"]

    alias, stale, mode, copy, wrong = [json.loads(raw) for _ in range(5)]
    args(alias)[3]["Mut"]["local"] = 2
    args(stale)[3]["Mut"]["proj"][0]["Range"][1] = 13
    args(mode)[3] = {"Shared": args(mode)[3]["Mut"]}
    args(copy)[4]["Value"] = {"Copy": 7}
    wrong["fns"][5]["body"][8]["kind"]["Assign"]["src"]["Copy"] = 8
    return f"""
private def repeatedRoot : J := {tree(alias)}
private def staleSlot : J := {tree(stale)}
private def changedMode : J := {tree(mode)}
private def copiedBox : J := {tree(copy)}
private def wrongByte : J := {tree(wrong)}

theorem decode_controls :
    WideMix.decode repeatedRoot = none ∧ WideMix.decode staleSlot = none ∧
    WideMix.decode changedMode = none ∧ WideMix.decode copiedBox = none ∧
    WideMix.decode wrongByte = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩

private def bytesOf (xs : List Int) := Value.array (xs.map (Value.num .u8))

private def input (k : Nat) : Frame
  | 0 => some (bytesOf [10,11,12,13])
  | 1 => some (bytesOf [20,21,22,23,24])
  | 2 => some (bytesOf [30,31,32,33,34,35])
  | 3 => some (bytesOf [40,41,42,43,44,45,46])
  | 4 => some (.num .usize k)
  | 5 => some (.num .u8 99)
  | _ => none

private def observe (k : Nat) (yes : Bool) : Option (List Value × Nat) := do
  let p ← Schema.decode witness
  let (t,c) ← WideMix.replay p (fun _ => yes) (input k) 7
  guard ((t 6).isNone && (t 7).isNone)
  return ([← t 0,← t 1,← t 2,← t 3],c)

private def originalArrays := some (([[10,11,12,13],[20,21,22,23,24],[30,31,32,33,34,35],
  [40,41,42,43,44,45,46]] : List (List Int)).map bytesOf,8)

-- k = 3 violates the precondition. The empty shared slice prevents a
-- successful helper call there, while a refusal takes no slices at all.
theorem execution_controls :
    observe 2 true = some ([[10,11,12,13],[20,21,99,23,24],[30,31,12,33,34,35],
      [40,41,12,43,44,45,46]].map bytesOf,8) ∧
    observe 2 false = originalArrays ∧ observe 3 true = none ∧ observe 3 false = originalArrays :=
  ⟨rfl,rfl,rfl,rfl⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "WideMix", CASES, ROOTS,
                   decode_controls=decode_controls)
