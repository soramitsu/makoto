import LocalCSecondRemoveRelease
import LocalCCleanupDrop

/-!
The destructor for mk_s5 samples the borrowed key and calls the
destructor for its first field, which samples that vector again. The
two objects have the same address. Capacity alone decides whether to
read the pointer and extent and reach the release.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run Same)
open LocalCEvaluation (Policy)
open LocalCCleanup (Paired freeInput freeInputInserts sampleAt sampled dropVector vectorRun
  called truth)
open LocalCTest (word)

def vector (v : Visible) (key : List Byte) (audit : Bool) :=
  let c := time key false
  let body := dropVector v 24 audit c (freeInput v)
  if audit then sampleAt c 40 24 24 (sampleAt c 41 24 24 body) else body

variable {v : Visible} {m u t : Memory} {base a b rows r : Nat} {key : List Byte}

theorem dropped (p : Policy) (s : Returned v m u base a b rows r key)
    (w : Claimed v u t key) :
    ∃ z, Paired v p t z (vector v key false) (vector v key true) ∧ Dropped v u z base a key := by
  have obj : LocalCReuse.Object v u 0 base a 6992 24 key := s.ready.registry.left
  have fixed {x n : Nat} (ok : x+n ≤ 928 ∨ 932 ≤ x) : Same u t x n :=
    fun _ _ => w.frame _ (by omega)
  have header := (fixed (by decide)).live obj.header
  have stat := s.ready.registry.ids.counts.stat
  have ptr : word v t 24 8 = some a := by
    apply (fixed (by decide)).wordAt
    rw [LocalCAggregate.publicWord (stat.pub (by decide))
      (LocalCAggregate.sliceLive (off := 0) obj.header (by decide))]
    exact congrArg (fun x => some x.ptr) obj.fields
  have cap : word v t (24+16) 8 = some key.length := by
    apply (fixed (by decide)).wordAt
    rw [LocalCAggregate.publicWord (stat.pub (by decide))
      (LocalCAggregate.sliceLive (off := 16) obj.header (by decide))]
    exact congrArg (fun x => some x.cap) obj.fields
  have current := (fixed (by decide)).wordAt s.ready.row
  have now := live key false
  have row : (time key false).row ≤ 35 := by simp [time]
  have wrap {z q q'} (body : Paired v p t z q q') :=
    sampled (site := 40) now row current (by decide) (by decide) (by decide) (.inl rfl) header
      (sampled (site := 41) now row current (by decide) (by decide) (by decide) (.inl rfl)
        header body)
  by_cases nil : key = []
  · subst key
    have empty := w.empty rfl
    subst t
    refine ⟨u,?_,stat,s.ready.registry.ids.counts.live,s.ready.drops,
      s.ready.registry.ids.counts.tick,fun ne => (ne rfl).elim,fun _ => rfl,fun _ _ => rfl⟩
    exact wrap (vectorRun now row (freeInputInserts v) cap (Paired.retain Run.skip))
  obtain ⟨z,free,done⟩ := released p s w nil
  have invoke := called now (freeInputInserts v) ptr cap free
  refine ⟨z,?_,done⟩
  apply wrap
  apply vectorRun now row (freeInputInserts v) cap
  have pos := List.length_pos_iff.mpr nil
  rw [truth,if_neg (by omega)]
  exact invoke

run_cmd do
  checkNativeProofAxioms ``dropped

end NativeProof.LocalCSecond.Remove
