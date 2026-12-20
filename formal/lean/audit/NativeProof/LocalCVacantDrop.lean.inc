import LocalCVacantFrame
import LocalCCleanupPair

/-!
Each input destructor frees its own acquired interval and preserves
the rest of the heap. Thread this fact through the key drop and the
value drop in execution order. The unused bytes have never been
allocated, so their final state comes from the earlier frame.
-/
namespace NativeProof.LocalCVacant
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles)
open LocalCPrepare (heap block event count used)
open LocalCCleanup (destroy start droppedVector Step secondVector nextSlot)
open LocalCTest (word)
open LocalCMove (Readable)
open LocalCAppend (Denied)
open LocalCHash (joinEval)

variable {m u s : Memory} {v : Visible} {i total j : Nat} {key val bs : List Byte}
  {f g : Files}

theorem released (step : Step v m u total i bs) (lo : 8192 ≤ j)
    (before : Outside i bs.length j → m j = .freed) : u j = .freed := by
  by_cases away : Outside i bs.length j
  · have bound := step.state.bound
    have idx := step.state.index
    have first : i ≤ used i bs := by unfold used; split <;> omega
    have frame : LocalCCleanup.Outside total i bs.length j := by
      unfold LocalCCleanup.Outside event
      unfold Outside at away
      omega
    exact (step.frame j frame).trans (before away)
  unfold Outside at away
  have ne : bs ≠ [] := by
    intro nil
    rw [nil,List.length_nil] at away
    omega
  have gone := (step.gone ne).2 (j - heap i) (by omega)
  rwa [Nat.add_sub_of_le (by omega : heap i ≤ j)] at gone

theorem afterDrops (p : Policy) (io : matchesFiles f g) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (live : ∀ i, i < count key val → Readable m (block i) 36)
    (rest : Remainder m key val) :
    ∃ u es, Eval p (destroy v key val false) m f () u f es ∧
      ∀ j, 8192 ≤ j → j < 8208 → u j = .freed := by
  obtain ⟨b,binding,env,frame⟩ := start p fail row empty live
  have order : used 0 key ≤ count key val := by
    unfold count
    generalize used 0 key = idx
    unfold used
    split <;> omega
  obtain ⟨t,left,first⟩ := droppedVector p env.state env.left (.inl rfl) order env.first
  obtain ⟨u,right,last⟩ := droppedVector p first.state (secondVector env first)
    (.inr rfl) (Nat.le_refl _) (nextSlot env first)
  obtain ⟨_,bindRun⟩ := binding.exec
  obtain ⟨_,_,_,run,_⟩ := (left.thenDo right).exec f g io
  have endRun : Eval p (.done ()) u f () u f [] := .done
  refine ⟨u,_,joinEval (bindRun f) (joinEval run endRun),?_⟩
  intro j lo hi
  apply released last lo
  intro awayValue
  apply released first lo
  intro awayKey
  exact (frame _ (by omega)).trans (rest j lo hi awayKey awayValue)

run_cmd do
  checkNativeProofAxioms ``released
  checkNativeProofAxioms ``afterDrops

end NativeProof.LocalCVacant
