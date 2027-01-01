import FrameRawEventTrials
import FrameFlatReplay

/-! The machine of toolchain/interp on the pinned kernel. -/

namespace NativeProof.Frames.Flat.Pinned
open TypeErasure RuntimeRefinement Raw.Pinned
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {calls : Calls} {c w : List Nat} {n b d fuel ticks : Nat} {yes : Bool}
    {h : Storage.Memory.Heap} {a : Vector.Allocator} {host : List Nat}

theorem verdicts (words : Raw.Events.Words c w n) (holds : Holds h b d c w) :
    verdict a host actualTyped Cursor.budget 8 typed8 h b d n =
      Raw.verdict actualTyped Cursor.budget (Storage.start typed8 (params c w n)) :=
  exact a host table rfl abi8 words holds (Nat.le_refl _)

theorem coverage : tested actualTyped 8 typed8 calls ↔ Raw.covered actualTyped typed8 calls :=
  criterion table rfl abi8

theorem logs (keep : List Nat) :
    recorded keep actualTyped 8 typed8 calls ↔ Raw.covered actualTyped typed8 calls :=
  replayed keep table rfl abi8

theorem refinement (all : Agrees actualTyped 8 typed8 calls) : Refines actualTyped 8 calls :=
  refines table rfl abi8 all

theorem trials : ∀ r ∈ Observed.trials,
    verdict a host actualTyped Cursor.budget 8 typed8 (supply r.cells r.weights) 1 2 r.columns =
      some (r.ticks,r.answer) := by
  intro r mem
  have words := Raw.Pinned.trialWidths r mem
  rw [verdicts words (supplied _ _)]
  exact Observed.replayed mem

run_cmd do
  checkNativeProofAxioms ``verdicts
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``logs
  checkNativeProofAxioms ``refinement
  checkNativeProofAxioms ``trials

end NativeProof.Frames.Flat.Pinned
