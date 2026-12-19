"""Replay each decoded array call and prove or refute its observed obligations."""

import json

from array_inputs import CASES
import flow_controls
import loan_matrix
import projection_terms


MODULES = [f"ObservedArray{name}" for name, *_ in CASES]
MODULES.append("ArrayStores")
NAMES = [f"ArrayCall.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
NAMES.append("ArrayCall.Cases.different_stores")
CONTROLS = [f"ArrayCall.Cases.{case}.{edit}.{name}" for case, _, _, _, edits, _ in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]

HEADER = """import ArrayRelease

namespace Makoto.S1.ArrayCall.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info, shape):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program : ArrayCall.Shape := {shape}
def observed : Inventory := {projection_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : ArrayCall.read witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes ArrayCall.read program := ⟨64,witness,encoded,parsed⟩
theorem matched : ArrayCall.Matches program observed := ⟨by core_refl, by decide +kernel⟩
"""


ACCEPT = """
theorem valid : Valid observed.rows := by
  simp only [observed,valid_cons,valid_nil,Row.valid,holds_cons,holds_nil,E.eval,
    Makoto.Seq.len,Makoto.V2.list_slice,List.length_take,List.length_drop,and_true,Kind.denote]
  repeat' apply And.intro
  all_goals intro ρ h; omega

theorem correct : ∀ q, CoreBytes.Projected bytes ArrayCall.read q → q.Correct :=
  ArrayCall.released source matched valid
"""


def rejection(case, info, failed, ints, lengths):
    i = [g["id"] for g in info["goals"]].index(failed)
    goal = info["goals"][i]
    if len(goal["binders"]) != len(ints) or len(ints) != len(lengths):
        raise ValueError(f"counterexample does not match {failed}")
    return f"""
private def probe : Row := {projection_terms.row(goal)}
private def sample : Env := {{
  ints := fun i => ({ints} : List Int)[i]?.getD 0
  lists := fun i => List.replicate (({lengths} : List Nat)[i]?.getD 0) 0 }}

theorem false_row :
    observed.rows[{i}]? = some probe ∧ probe.id = "{failed}" ∧ ¬ probe.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  refine (show ¬ probe.claim.eval sample 0 from ?_) (h sample ?_)
  · simp only [probe,E.eval]
    decide +kernel
  · simp only [probe,holds_cons,holds_nil,E.eval]
    repeat' first
      | apply And.intro
      | exact zero_bytes {lengths[0]}
      | decide +kernel

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ ArrayCall.Matches program {case}.observed :=
  ArrayCall.refused {case}.source {case}.valid {case}.matched source matched
    (fun v => false_row.2.2 (v _ (List.mem_of_getElem? false_row.1)))
"""


def ownership_controls(tool, case, src):
    if case == "CalcBox":
        if src.count(b"z: Box<u8>)") != 2 or src.count(b"x, z);") != 1:
            raise ValueError("missing Box argument")
        duplicate = src.replace(b"z: Box<u8>)", b"z: Box<u8>, w: Box<u8>)", 1)
        loan_matrix.check_source(tool, duplicate.replace(b"x, z);", b"x, z, z);"), "E0652")
        loan_matrix.check_source(tool, src.replace(b"x, z);", b"x, z);\n    let y = *z;"), "E0650")
    elif case == "TakeBox":
        if src.count(b"a[0] = *z;") != 1:
            raise ValueError("missing unbox")
        loan_matrix.check_source(tool, src.replace(b"a[0] = *z;", b"a[0] = *z;\n    let y = *z;"),
                                 "E0650")


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, src, count, digest, edits, shape in CASES:
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info, shape) + ACCEPT
        if controls:
            if kamotsu is not None:
                ownership_controls(kamotsu, case, src)
            for edit, old, new, changes, failed, ints, lengths, changed in edits:
                if src.count(old) != 1:
                    raise ValueError(f"missing or repeated mutation site for {case}.{edit}")
                candidate = src.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(failed,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals, changed)
                text += rejection(case, goals, failed, ints, lengths) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.ArrayCall.Cases\n"
        (directory / f"ObservedArray{case}.lean").write_bytes(text.encode("utf-8"))
    (directory / "ArrayStores.lean").write_bytes((HERE / "ArrayStores.lean").read_bytes())
