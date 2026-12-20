import LocalCSecondStep

/-!
Rebuild the clock with row two and the current drop count. Both
descriptors are sampled even when their capacities are zero.
-/
namespace NativeProof.LocalCSecond
open LocalCCleanup (Paired sampleAt dropVector freeInput sampled vectorRun freeInputInserts
  called truth)
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run used heap address clockAt)
open LocalCEvaluation (Policy)
open LocalCImages (CanOpen)
open LocalCTransferLog (Clock)
open LocalCBucketEnd (initializedWord)

def time (total i : Nat) : Clock := ⟨2,total+i,true,false⟩

def vector (v : Visible) (a total i : Nat) (audit : Bool) :=
  let body := dropVector v a audit (time total i) (freeInput v)
  if audit then sampleAt (time total i) 41 a 24 body else body

variable {m u : Memory} {v : Visible} {base total i a ptr : Nat} {bs : List Byte}

theorem State.clock (env : State v m base total i) : clockAt m = time total i := by
  unfold clockAt
  rw [(initializedWord env.row).2,(initializedWord env.tick).2,(initializedWord env.active).2]
  rfl

theorem State.allowed (env : State v m base total i) : CanOpen (time total i) := by
  have bound := env.bound
  have idx := env.index
  exact ⟨rfl,by simp [time],by simp [time],by change total+i < 2^64;omega⟩

theorem emptyStep (env : State v m base total i) : Step v m m base total i ptr [] := by
  exact ⟨by simpa only [used,if_true] using env,fun _ => rfl,
    fun ne => (ne rfl).elim,fun ne => (ne rfl).elim,fun _ _ => rfl⟩

theorem droppedVector (p : Policy) (env : State v m base total i) (vec : Vector v m a ptr bs)
    (whereAt : a = 4096 ∨ a = 4120) (progress : used i bs ≤ total)
    (current : bs ≠ [] → Slot v m 0 (base+i) ptr bs.length) :
    ∃ u, Paired v p m u (vector v a total i false) (vector v a total i true) ∧
      Step v m u base total i ptr bs := by
  have now : CanOpen (time total i) := env.allowed
  have row : (time total i).row ≤ 35 := by simp [time]
  simp only [vector,if_true,Bool.false_eq_true,if_false]
  by_cases nil : bs = []
  · subst bs
    refine ⟨m,?_,emptyStep env⟩
    exact sampled (site := 41) now row env.row (by decide) (by omega) (by omega) (.inl rfl) vec.live
      (vectorRun now row (freeInputInserts v) vec.cap (Paired.retain Run.skip))
  rw [used,if_neg nil] at progress
  obtain ⟨u,free,done⟩ := freeRun p env progress (current nil) nil vec.bound
  have call := called now (freeInputInserts v) vec.ptr vec.cap free
  refine ⟨u,?_,done⟩
  apply sampled (site := 41) now row env.row (by decide) (by omega) (by omega) (.inl rfl) vec.live
  apply vectorRun now row (freeInputInserts v) vec.cap
  have pos := List.length_pos_iff.mpr nil
  rw [truth,if_neg (by omega)]
  exact call

run_cmd do
  checkNativeProofAxioms ``State.clock
  checkNativeProofAxioms ``State.allowed
  checkNativeProofAxioms ``emptyStep
  checkNativeProofAxioms ``droppedVector

end NativeProof.LocalCSecond
