"""Replay independent box grants with permuted slice roots through branches, loops and recursion."""

import json

from chain_inputs import CASES
from chain_print import Quoter
from cross_cases import OPTION_BYTE
import flow_controls
import projection_terms


MODULES = [f"ObservedChain{name}" for name, *_ in CASES]
NAMES = [f"Chain.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Chain.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]

HEADER = """import ChainRelease

namespace Makoto.S1.Chain.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private structure Evidence where
  row : Row
  lines : List String
  ok : row.checked = true
  printed : lines = row.lines

private def proveRow (r : Row) (s : List String) (ok : r.checked = true) (printed : s = r.lines) : Evidence :=
   ⟨r,s,ok,printed⟩

private def inventory (es : List Evidence) : Inventory :=
  ⟨2,es.map Evidence.row,es.map Evidence.lines⟩

private theorem inventory_ok (es : List Evidence) (q : Chain.Shape) (h : q.goals = (inventory es).rows)
    (unique : decide ((inventory es).rows.map Row.id).Nodup = true) :
    Chain.Matches q (inventory es) := by
  refine ⟨h,?_⟩
  simp only [Inventory.checked,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨rfl,unique⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact a.ok
  · simp only [inventory,List.map_map]
    exact List.map_congr_left fun e _ => e.printed
"""


def evidence(raw, info, shape, quoter):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program : Chain.Shape := {shape}
private def evidence : List Evidence := {quoter.rows(info)}
def observed : Inventory := inventory evidence

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : Chain.decode witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes Chain.decode program := ⟨64,witness,encoded,parsed⟩
theorem matched : Chain.Matches program observed :=
  inventory_ok evidence program (by core_refl) (by decide +kernel)
"""


ACCEPT = """
theorem valid : Valid observed.rows := (Chain.matches_iff source matched).mpr (by decide +kernel)

theorem correct : ∀ t, CoreBytes.Projected bytes Chain.decode t → t.Correct :=
  Chain.released source matched valid
"""


def rejection(case, info, failed, values, sizes, grants, flag):
    i = [g["id"] for g in info["goals"]].index(failed)
    goal = info["goals"][i]
    names = goal["binders"]
    if not (values.keys() | sizes.keys() | set(grants)) <= set(names):
        raise ValueError(f"counterexample does not match {failed}")
    ints = [values.get(n, 0) for n in names]
    roots = {"_p": 4, "_q": 5, "_r": 6}
    lengths = [sizes.get(n, roots.get(n[-2:], 0)) for n in names]
    opts = "[" + ", ".join("some 0" if n in grants else "none" for n in names) + "]"
    return f"""
private def probe : Row := {projection_terms.row(goal)}
private def sample : Env := {{
  ints := fun i => ({ints} : List Int)[i]?.getD 0
  lists := fun i => List.replicate (({lengths} : List Nat)[i]?.getD 0) 0
  flags := fun _ => {str(flag).lower()}
  options := fun i => ({opts} : List (Option Int))[i]?.getD none }}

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
      | exact True.intro
      | exact zero_bytes 2
      | exact zero_bytes 4
      | exact zero_bytes 5
      | exact zero_bytes 6
      | exact okByte
      | exact fun _ h => False.elim (Option.noConfusion h)
      | decide +kernel
      | rfl
      | exact fun u => False.elim (Bool.false_ne_true u)
      | exact fun u => False.elim (Ne.symm Bool.false_ne_true u)
      | intro

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ Chain.Matches program {case}.observed :=
  Chain.refused {case}.source {case}.valid {case}.matched source matched
    (fun h => false_row.2.2 (h _ (List.mem_of_getElem? false_row.1)))
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, (src, shape), count, digest, edits in CASES:
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec), alloc=True)
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        quoter = Quoter()
        text = evidence(raw, info, shape, quoter) + ACCEPT
        if controls:
            text += OPTION_BYTE
            for edit, candidate, changed, changes, failed, *sample in edits:
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                                   open_ids=(failed,), alloc=True)
                text += f"\nnamespace {edit}\n" + evidence(altered, goals, changed, quoter)
                text += rejection(case, goals, failed, *sample)
                text += f"\nend {edit}\n"
        text = HEADER + f"\nnamespace {case}\n" + quoter.declarations() + "\n" + text
        text += f"\nend {case}\n\nend Makoto.S1.Chain.Cases\n"
        (directory / f"ObservedChain{case}.lean").write_bytes(text.encode("utf-8"))
