import audit.NativeProof.MixedReceipt
import audit.NativeProof.MixedParserCases
import audit.NativeProof.ScopedEqualityCases

namespace NativeProof.MixedSourceCases
open MixedGoal MixedParser.Cases DirectAffineGoal BinderRead

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def ds : List MixedDeclarations.Decl := [(1,.int),(6,.int),(7,.int),(0,.int)]
private def policy : Scheduler.Hints := ⟨fun _ => false,fun _ _ => false,fun _ => false⟩
private def run (c : Int) := prepareSource ds (claim c) [premise] 8 .disabled policy 100

/-- Feed the actual signed words of the constant contradiction through all
four fixed checker definitions. This uses the existing three-column kernel
fixture at the same matrix rather than repeating its interpreter trace. -/
theorem positive_receipt : ∃ rows : Branches, run 1 = some (2,rows) ∧
    MixedReceipt.check ScopedEquality.Cases.kernel 2048 2 rows [[1]] = true := by
  refine ⟨[[Prefix.rowOf [-1,0,0]]],?_,?_⟩
  · cbv
  · decide +kernel

private def assignment (x y : Int) (p : Nat) : BinderRead.Source Unit :=
  .num (if p = 3 then x else y)

private theorem typed (x y : Int) : MixedDeclarations.Typed ds (assignment x y) := by
  intro p id t atPos _
  have inside := List.mem_of_getElem? atPos
  simp only [ds,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at inside
  rcases inside with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

/-- Exercise the end-to-end theorem on arbitrary x and y with the same fixed
receipt, including assignments other than the one used by the CLI fixture. -/
theorem source_by_replay (x y : Int)
    (ordered : y ≤ x) :
    DirectFormula.original 8 (claim 1) (sourceEnv ds (assignment x y)) = some (.p true) := by
  obtain ⟨rows,done,receipt⟩ := positive_receipt
  apply MixedReceipt.checked_source ds (claim 1) [premise] 8 .disabled policy 100 2 rows done
    ScopedEquality.Cases.kernel 2048 [[1]] receipt
    (assignment x y) (typed x y)
  intro p hp
  rw [List.mem_singleton.mp hp]
  change some (RawGround.V.p (!decide (x < y))) = some (.p true)
  simp [Int.not_lt.mpr ordered]

/-- The same source assignment rules out *every* certificate for the false
edit, including different weights, different interpreter fuel or checker IDs. -/
theorem false_replay (k : Kernel) (w : Nat) (rows : Branches) (ran : run (-1) = some (w,rows)) :
    ¬Accepted k w rows := by
  intro evidence
  have result := checked_source ds (claim (-1)) [premise] 8 .disabled policy 100 w rows ran k evidence
    (assignment 7 7) (typed 7 7) (by
      intro p hp
      rw [List.mem_singleton.mp hp]
      decide +kernel)
  have refuted : DirectFormula.original 8 (claim (-1)) (sourceEnv ds (assignment 7 7)) = some (.p false) := by
    decide +kernel
  rw [refuted] at result
  contradiction

end NativeProof.MixedSourceCases
