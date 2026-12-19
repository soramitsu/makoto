"""Replay mixed projected calls through branches, loops and recursion."""

import json

from cross_inputs import CASES
import flow_controls
import projection_terms


MODULES = [f"ObservedCross{name}" for name, *_ in CASES]
NAMES = [f"Cross.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Cross.Cases.{case}.{edit}.{name}" for case, _, _, _, edits, _ in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]

HEADER = """import CrossRelease

namespace Makoto.S1.Cross.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info, shape):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program : Cross.Shape := {shape}
def observed : Inventory := {projection_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : Cross.decode witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes Cross.decode program := ⟨64,witness,encoded,parsed⟩
theorem matched : Cross.Matches program observed := ⟨by core_refl, by decide +kernel⟩
"""


ACCEPT = """
theorem valid : Valid observed.rows := (Cross.matches_iff source matched).mpr (by decide +kernel)

theorem correct : ∀ t, CoreBytes.Projected bytes Cross.decode t → t.Correct :=
  Cross.released source matched valid
"""

OPTION_BYTE = """
private theorem okByte : ∀ w : Int, some (0 : Int) = some w → (0 : Int) ≤ w ∧ w ≤ 255 := by
  intro w h
  simp at h
  omega
"""


def rejection(case, info, failed, ints, lengths, flags, options):
    i = [g["id"] for g in info["goals"]].index(failed)
    goal = info["goals"][i]
    if any(len(xs) != len(goal["binders"]) for xs in (ints, lengths, flags, options)):
        raise ValueError(f"counterexample does not match {failed}")
    opts = "[" + ", ".join("none" if n is None else f"some {n}" for n in options) + "]"
    return f"""
private def probe : Row := {projection_terms.row(goal)}
private def sample : Env := {{
  ints := fun i => ({ints} : List Int)[i]?.getD 0
  lists := fun i => List.replicate (({lengths} : List Nat)[i]?.getD 0) 0
  flags := fun i => ({str(flags).lower()} : List Bool)[i]?.getD false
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
      | exact zero_bytes 4
      | exact zero_bytes 1
      | exact okByte
      | decide +kernel
      | rfl
      | exact fun u => False.elim (Bool.false_ne_true u)

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ Cross.Matches program {case}.observed :=
  Cross.refused {case}.source {case}.valid {case}.matched source matched
    (fun h => false_row.2.2 (h _ (List.mem_of_getElem? false_row.1)))
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, src, count, digest, edits, shape in CASES:
        alloc = b"uses alloc" in src
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec), alloc=alloc)
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info, shape) + ACCEPT
        if controls:
            text += OPTION_BYTE
            for edit, old, new, changes, failed, ints, lengths, flags, options, changed in edits:
                if src.count(old) != 1:
                    raise ValueError(f"missing or repeated mutation site for {case}.{edit}")
                candidate = src.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                                   open_ids=(failed,), alloc=alloc)
                text += f"\nnamespace {edit}\n" + evidence(altered, goals, changed)
                text += rejection(case, goals, failed, ints, lengths, flags, options)
                text += f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Cross.Cases\n"
        (directory / f"ObservedCross{case}.lean").write_bytes(text.encode("utf-8"))
