import StoreEffects
import RegisterWrites

namespace Norito.Release.StoreWriteback
open Norito.Native.Flow Norito.Release.StoreEffects Norito.Release.RegisterWrites

/-- SP writeback is represented by Flow's stack depth, and a GPR writeback by
    the integer register file. Validate both against the operand decoder. -/
def stackDelta (op : Store) : Int :=
  if op.base = 31 then -(op.writeback.getD 0) else 0

def checkedWord (w : Nat) := match StoreEffects.decode w with
  | none => false
  | some none => true
  | some (some op) => match destinations w with
    | none => false
    | some ds => stackEffect w == some (stackDelta op) &&
        (op.base == 31 || op.writeback.isNone || ds.contains op.base)

theorem effects {w op} (ok : checkedWord w = true) (decoded : StoreEffects.decode w = some (some op))
    (regs : Nat → StoreEffects.W) (sp : StoreEffects.W) :
    stackEffect w = some (stackDelta op) ∧
    ∃ ds, destinations w = some ds ∧ ∀ x ∈ intWrites op regs sp, x.1 ∈ ds := by
  cases defs : destinations w with
  | none => simp [checkedWord,decoded,defs] at ok
  | some ds =>
    simp only [checkedWord,decoded,defs,Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨ok.1,ds,rfl,?_⟩
    by_cases stack : op.base = 31
    · simp [intWrites,stack]
    · cases wb : op.writeback with
      | none => simp [intWrites,updatedBase,stack,wb]
      | some offset =>
        have base : op.base ∈ ds := by simpa [stack,wb,List.contains_iff_mem] using ok.2
        simpa [intWrites,updatedBase,stack,wb] using base

end Norito.Release.StoreWriteback
