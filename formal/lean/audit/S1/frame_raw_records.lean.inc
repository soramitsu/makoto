import FrameRawPinned
import FrameRawObserved

/-! This proof uses the actual program emitted by the pinned Core reader.
    Kernel reduction checks the ordinary value driver on every recorded
    input, independently of the Rust comparison in the launcher. -/

namespace NativeProof.Frames.Observed
open RuntimeTrace RuntimeEntry TypeErasure Raw.Pinned RuntimeRefinement HostMatrixSource
set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option cbv.maxSteps 12000000
set_option maxRecDepth 50000

/-- Computing the projected list directly avoids reducing an intermediate
    array builder for each expression. The projection itself is unchanged. -/
@[cbv_eval] theorem arrayView (s : Storage.Locals) :
    Storage.view s = (s.toList.map Storage.Cell.value).toArray := by
  simp [Storage.view, ← Array.toList_map]

def same (r : Observation) : Bool :=
  Raw.verdict actualTyped Cursor.budget (Storage.start typed8 (params r.cells r.weights r.columns))
    == some (r.ticks,r.answer)

theorem check : trials.all same = true := by cbv

theorem replayed {r : Observation} (mem : r ∈ trials) :
    Raw.verdict actualTyped Cursor.budget (Storage.start typed8 (params r.cells r.weights r.columns))
      = some (r.ticks,r.answer) :=
  beq_iff_eq.mp (List.all_eq_true.mp check r mem)

theorem unchanged {r : Observation} (mem : r ∈ trials) {b : Bool} {n fuel : Nat}
    (ran : Raw.verdict actualTyped fuel (Storage.start typed8 (params r.cells r.weights r.columns)) =
      some (n,b)) : n = r.ticks ∧ b = r.answer :=
  Prod.mk.inj (unique ran (replayed mem))

theorem covered : Raw.covered actualTyped typed8 (calls trials) :=
  histories fun _ mem => ⟨_,replayed mem⟩

theorem storage : Storage.covered actualTyped typed8 (calls trials) :=
  acceptance.mp covered

theorem accepted (before after : List Coeff) (size : before.length + 1 + after.length ≤ 65536) :
    Host (calls trials) (padded before after) (selection before after) (.ok true) :=
  reported (r := negative) (by simp [trials]) (sent before after size)

theorem observed (before after : List Coeff) (size : before.length + 1 + after.length ≤ 65536) :
    RuntimeVerdict.defaultCheck actualTyped 8 (padded before after) (selection before after) = some true :=
  Raw.Pinned.production covered (accepted before after size)

theorem cancels : Host (calls trials) [[-1,1],[0,-1]] [1,1] (.ok true) :=
  reported (r := cancellation) (by simp [trials]) (by decide +kernel)

theorem twoColumns :
    RuntimeVerdict.defaultCheck actualTyped 8 [[-1,1],[0,-1]] [1,1] = some true :=
  Raw.Pinned.production covered cancels

theorem refutes (x : Int) :
    ¬ (∀ row ∈ ([[-1,1],[0,-1]] : List (List Coeff)),
        0 ≤ NativeProof.value (HostMatrix.sourceRow row) [x]) := by
  apply Raw.Pinned.sound covered [x] _ cancels
  intro row mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> rfl

theorem faithful (b : Bool) (n : Nat)
    (changed : n ≠ 95 ∨ b ≠ true) (fuel : Nat) :
    Raw.verdict actualTyped fuel (Storage.start typed8 (params [1,1,0] [1] 1)) ≠ some (n,b) := by
  intro ran
  obtain ⟨ticks,result⟩ := unchanged (r := negative) (by simp [trials]) ran
  rcases changed with bad | bad
  · exact bad ticks
  · exact bad result

run_cmd do
  checkNativeProofAxioms ``check
  checkNativeProofAxioms ``replayed
  checkNativeProofAxioms ``covered
  checkNativeProofAxioms ``storage
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``twoColumns
  checkNativeProofAxioms ``refutes
  checkNativeProofAxioms ``faithful

end NativeProof.Frames.Observed
