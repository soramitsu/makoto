import LocalCArenaLoop

/-!
For the concrete first row, reserve the sixteen bytes between the
constructor scratch and the event array for field_count and descriptors.
The two counters have static storage duration. No additional scratch
or payload bytes are initialized.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible)
open LocalCPrepare (Same Initial startup)
open LocalCTableInit (Zero)
open LocalCArena (rows rendered)
open LocalCRecord (text)

def initialized : Memory := fun j =>
  if 4384 ≤ j ∧ j < 4400 then .byte 0 else startup j

theorem initializedCounts : Zero initialized 4384 16 := by
  intro i hi
  exact if_pos (by omega : 4384 ≤ 4384+i ∧ 4384+i < 4400)

theorem initializedState {v : Visible} (s : Initial v startup) : Initial v initialized := by
  refine ⟨⟨s.s.visible,?_⟩,?_,?_,?_⟩
  · intro j hj
    unfold initialized
    split
    · nofun
    · exact s.s.writable j hj
  · intro j lo hi
    rw [initialized,if_neg (by omega)]
    exact s.zero j lo hi
  · intro j lo hi
    rw [initialized,if_neg (by omega)]
    exact s.drops j lo hi
  · intro j lo hi
    rw [initialized,if_neg (by omega)]
    exact s.free j lo hi

theorem untouched : Same startup initialized 8208 48 :=
  fun j _ => if_neg (by omega : ¬(4384 ≤ 8208+j ∧ 8208+j < 4400))

-- Empty keys do not reserve an ID. The two independent observations
-- of equal arguments use distinct allocation addresses.
theorem eventExamples :
    rendered [] [] = [] ∧
    rendered [] [255] = text "A 1 8192 1\nF 1 8192 1\n" ∧
    rendered [0,255] [] = text "A 1 8192 2\nF 1 8192 2\n" ∧
    rendered [0] [0] = text "A 1 8192 1\nA 2 8200 1\nF 1 8192 1\nF 2 8200 1\n" := by
  decide

run_cmd do
  checkNativeProofAxioms ``initializedCounts
  checkNativeProofAxioms ``initializedState
  checkNativeProofAxioms ``untouched
  checkNativeProofAxioms ``eventExamples

end NativeProof.LocalCSnapshot
