"""Bind each multi-site observation to decoded Core and prove or refute its rows."""

import json

import flow_controls
from multi_inputs import CASES
import projection_terms


MODULES = [f"ObservedMulti{name}" for name, *_ in CASES]
NAMES = [f"Multi.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Multi.Cases.{case}.{edit}.{name}" for case, _, _, _, edits, _ in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]

HEADER = """import MultiRelease

namespace Makoto.S1.Multi.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info, shape):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program : Multi.Shape := {shape}
def observed : Inventory := {projection_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : Multi.decode witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes Multi.decode program := ⟨64,witness,encoded,parsed⟩
theorem matched : Multi.Matches program observed := ⟨by core_refl, by decide +kernel⟩
"""


ACCEPT = """
theorem valid : Valid observed.rows := (Multi.matches_iff source matched).mpr (by decide +kernel)

theorem correct : ∀ t, CoreBytes.Projected bytes Multi.decode t → t.Correct :=
  Multi.released source matched valid
"""


def rejection(case, info, failed, values, flags, sizes):
    i = [g["id"] for g in info["goals"]].index(failed)
    goal = info["goals"][i]
    names = goal["binders"]
    if not values.keys() <= set(names):
        raise ValueError(f"unbound counterexample variable in {failed}")
    ints = [values.get(name, 0) for name in names]
    # Every version of a root denotes an all-zero list of the declared size.
    n, m = sizes
    lengths = [n if name.endswith("_p") else m if name.endswith("_q") else 0 for name in names]
    return f"""
private def probe : Row := {projection_terms.row(goal)}
private def sample : Env := {{
  ints := fun i => ({ints} : List Int)[i]?.getD 0
  lists := fun i => List.replicate (({lengths} : List Nat)[i]?.getD 0) 0
  flags := fun _ => {str(flags).lower()} }}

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
      | exact zero_bytes {n}
      | exact zero_bytes {m}
      | decide +kernel
      | rfl
      | exact fun u => False.elim (Bool.false_ne_true u)

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ Multi.Matches program {case}.observed :=
  Multi.refused {case}.source {case}.valid {case}.matched source matched
    (fun h => false_row.2.2 (h _ (List.mem_of_getElem? false_row.1)))
"""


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
            for edit, candidate, expected, changes, failed, values, flags, sizes in edits:
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                                   open_ids=(failed,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals, expected)
                text += rejection(case, goals, failed, values, flags, sizes) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Multi.Cases\n"
        (directory / f"ObservedMulti{case}.lean").write_bytes(text.encode("utf-8"))
