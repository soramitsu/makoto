import FrameRawRecords
import ScalarHostMatrices

/-! This source discharges the interpreter assumption for the observed
    calls. The two host invocations below form a nonempty batch. -/

namespace Makoto.S1.ScalarHost.Finite
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open Frames.Observed Frames.Raw.Pinned EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def source : Source (calls trials) :=
  ⟨actualTyped,8,5,6,7,typed8,rfl,abi8,
    by rw [programErasure]; rfl, by rw [programErasure]; rfl,
    by rw [programErasure]; rfl, by rw [programErasure]; rfl, storage⟩

theorem replay {ms : List EvidenceReplay.Matrix} {ws : List Weights}
    (ok : Batch (calls trials) ms ws) :
    ∃ needed, ∀ fuel, needed ≤ fuel →
      (ms.zip ws).all (fun (m,w) => MixedReceipt.invoke source.kernel fuel m w) = true :=
  enough source ok

theorem paired (before after : List Coeff) (size : before.length + 1 + after.length ≤ 65536) :
    Batch (calls trials) [padded before after, [[-1,1],[0,-1]]] [selection before after,[1,1]] :=
  .cons (accepted before after size) (.cons cancels .nil)

theorem shared (before after : List Coeff) (size : before.length + 1 + after.length ≤ 65536) :
    ∃ needed, ∀ fuel, needed ≤ fuel →
      MixedReceipt.invoke source.kernel fuel (padded before after) (selection before after) = true ∧
      MixedReceipt.invoke source.kernel fuel [[-1,1],[0,-1]] [1,1] = true := by
  obtain ⟨needed,run⟩ := replay (paired before after size)
  exact ⟨needed,fun fuel bound => by simpa using run fuel bound⟩

run_cmd do
  checkNativeProofAxioms ``source
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``shared

end Makoto.S1.ScalarHost.Finite
