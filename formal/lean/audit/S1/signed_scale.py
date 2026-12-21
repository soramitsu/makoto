"""Rebuild signed countdowns with runtime coefficients and replay signed cut counterexamples."""

import json

import flow_controls
import flow_terms


B = 2**63
ALL = list(range(1, 15))
# The last fields of each edit are the changed ordered goal positions
# and one cut (n, factor, out) per false claim. Multiplication overflow
# and addition overflow must be witnessed at separate cut states.
CASES = (
    ("Mixed", (10, -3, 4, -7, 8, 30, 40, -307, 408),
     "2d59d33e8b890b2c94672fafbb0f7fdbdf23cc88c4b90558876da703e326453e", (
        ("TightLow", (10, -3, 4, -7, 8, 29, 40, -307, 408), ALL[2:],
         [(7, "s2.invariant_preserved.3", 10, -3, -7)]),
        ("TightHigh", (10, -3, 4, -7, 8, 30, 39, -307, 408), ALL[3:],
         [(8, "s2.invariant_preserved.4", 10, 4, 8)]),
        ("Post", (10, -3, 4, -7, 8, 30, 40, -306, 408), [13],
         [(13, "s9.postcondition.1", 0, 0, -307)]))),
    ("Low", (1, -B, -1, 0, 1, B, 0, -B, 1),
     "6f9c8f56f8fa71d80ba5d6b46fb5b0b21c35894163147e3476a72a8c59403b6c", (
        ("MulLow", (2, -B//2-1, 0, 0, 3, B+2, 0, -2*B-4, 3), ALL,
         [(10, "s4.overflow.1", 2, -B//2-1, 2), (11, "s5.overflow.1", 1, -1, -B)]),
        ("AddLow", (1, -B, -1, -1, 0, B, 0, -B-1, 0), ALL,
         [(11, "s5.overflow.1", 1, -B, -1)]))),
    ("High", (1, 0, B-1, -1, 0, 0, B-1, -1, B-1),
     "45f73d91cb47dbb7c0d05bb754098068998ab2f2638237d79e27bc1cdec9d3fe", (
        ("MulHigh", (2, 0, B//2, -3, 0, 0, B, -3, 2*B), ALL,
         [(10, "s4.overflow.1", 2, B//2, -1), (11, "s5.overflow.1", 1, 1, B-1)]),
        ("AddHigh", (1, 0, B-1, 0, 1, 0, B-1, 0, B), ALL,
         [(11, "s5.overflow.1", 1, B-1, 1)]))),
)

MODULES = ["ObservedSignedScale" + name for name, *_ in CASES]
NAMES = [f"SignedScale.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"SignedScale.Cases.{case}.{edit}.{name}" for case, _, _, edits in CASES
            for edit, _, _, failures in edits
            for name in ["rejected", *(f"false_row_{i}" for i, *_ in failures)]]
CONTROLS += ["SignedScale.Cases.Mixed.decode_controls"]


def source(args):
    cap, lo, hi, base, top, fall, rise, lower, upper = args
    return f"""fn scale(seed: i64, factor: i64, bias: i64) -> i64
    requires 0 <= seed
    requires seed <= {cap}
    requires {lo} <= factor
    requires factor <= {hi}
    requires {base} <= bias
    requires bias <= {top}
    ensures {lower} <= result
    ensures result <= {upper}
{{
    let mut n = seed;
    let mut out = bias;
    while n > 0
        invariant 0 <= n
        invariant n <= {cap}
        invariant {base} - ({cap} - n as int) * {fall} <= out as int
        invariant out as int <= {top} + ({cap} - n as int) * {rise}
        decreases n as int
    {{
        out = n * factor + out;
        n = n - 1;
    }}
    out
}}

fn main() {{}}
""".encode()


def evidence(raw, info, args):
    from production import tree

    shape = ", ".join(str(v) for v in args)
    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def model : Shape := ⟨{shape}⟩
def observed : Inventory := {flow_terms.inventory(info, signed=True)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : decode witness = some model := by core_refl
theorem source : CoreBytes.Projected bytes decode model := ⟨64,witness,encoded,parsed⟩
theorem matched : Matches model observed := ⟨by core_refl,by decide +kernel⟩
"""


ACCEPT = """
theorem valid : Valid observed.goals :=
  checked source matched (by decide +kernel)

theorem correct : ∀ q, CoreBytes.Projected bytes decode q → q.Correct :=
  released source matched valid
"""


def controls(raw):
    from production import tree

    wrapped = json.loads(raw)
    loop = wrapped["fns"][5]["body"][2]["kind"]["While"]
    loop["body"][0]["kind"]["Let"]["rv"]["Binary"]["op"] = "MulWrap"
    wrong = json.loads(raw)
    loop = wrong["fns"][5]["body"][2]["kind"]["While"]
    loop["body"][1]["kind"]["Let"]["rv"]["Binary"]["rhs"]["Copy"] = 2
    return f"""
private def wrapping : J := {tree(wrapped)}
private def stale : J := {tree(wrong)}
theorem decode_controls :
    decode wrapping = none ∧ decode stale = none ∧ observed.wellFormed = false :=
  ⟨by core_refl,by core_refl,by decide +kernel⟩
"""


def rejection(case, info, failures):
    text = ""
    for i, name, n, f, y in failures:
        row = info["goals"][i-1]
        if row["id"] != "main::scale#" + name:
            raise ValueError("unexpected signed failure position")
        text += f"""
private def row{i} : Goal := {flow_terms.goal(row, signed=True)}

theorem false_row_{i} :
    observed.goals[{i-1}]? = some row{i} ∧ row{i}.id = "{row['id']}" ∧ ¬ row{i}.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have witness := ok (probe model {n} ({f}) ({y}))
  simp [row{i},Fits,FitsAt,Holds,Term.holds,Term.val,probe,model] at witness
"""
    i = failures[0][0]
    return text + f"""
theorem rejected :
    ¬ model.Safe ∧ bytes ≠ {case}.bytes ∧ observed.goals ≠ {case}.observed.goals ∧
      ¬ Matches model {case}.observed :=
  refused {case}.source {case}.matched {case}.valid source matched (fun h =>
    false_row_{i}.2.2 (h _ (List.mem_of_getElem? false_row_{i}.1)))
"""


def generate(directory, exe, work, with_controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, args, digest, edits in CASES:
        src = source(args)
        raw, info = observe(exe, work, src, spec, flow=True, flow_count=14)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected signed Core for {case}")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        text = f"""import SignedScaleRelease
namespace Makoto.S1.SignedScale.Cases.{case}
open Windows NativeProof.CoreJson
open Bridge (Inventory Goal Valid Fits FitsAt Holds Term)
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""
        text += evidence(raw, info, args) + ACCEPT
        if with_controls:
            if case == "Mixed":
                text += controls(raw)
            for edit, shape, changes, failures in edits:
                altered = source(shape)
                changed, goals = observe(exe, work, altered, spec, flow=True, flow_count=14)
                flow_controls.compare_rows(info, goals, changes)
                ids = tuple("main::scale#" + name for _, name, *_ in failures)
                if kamotsu is not None:
                    verify_release(kamotsu, changed, goals, sources=(altered, spec), open_ids=ids)
                text += f"\nnamespace {edit}\n" + evidence(changed, goals, shape)
                text += rejection(case, goals, failures) + f"end {edit}\n"
        text += f"\nend Makoto.S1.SignedScale.Cases.{case}\n"
        (directory / f"ObservedSignedScale{case}.lean").write_text(text, encoding="utf-8")
