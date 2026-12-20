import LocalCGrant

/-!
Reject calls outside a table operation and multiple requests within
one operation. For a completed non-refused call, derive room for its
registry entry and freedom of every destination byte by inversion.
All statements apply to arbitrary continuations and initial files.
-/
namespace NativeProof.LocalCGrant
open LocalCFrame (Visible Memory inside)
open LocalCEvaluation (Eval Files Policy Event chain)
open LocalCPrepare (assign reserve Updated)
open LocalCImages (Code)
open LocalCHash (load perform)
open LocalCLookupIO (seq)
open LocalCTest (word)

variable {v : Visible} {p : Policy} {m u : Memory} {f g : Files}
  {es : List Event} {a n j i r : Nat} {k : Nat → Code}

private theorem loaded {b : Nat} (got : word v m a n = some b)
    (run : Eval p (load v a n k) m f () u g es) :
    ∃ tail, Eval p (k b) m f () u g tail := by
  obtain ⟨pub,step,same,value⟩ := LocalCHash.wordLoad got
  rw [load,perform,if_pos pub] at run
  cases run with
  | access also next =>
    cases Option.some.inj (step.symm.trans also)
    simp only [same,value] at next
    exact ⟨_,next⟩

theorem outside (inactive : word v m 880 4 = some 0) :
    ¬ Eval p (allocate v k) m f () u g es := by
  intro run
  unfold allocate at run
  obtain ⟨_,tail⟩ := loaded inactive run
  rw [if_pos rfl] at tail
  cases tail

theorem duplicate (active : word v m 880 4 = some 1) (sent : word v m 7032 8 = some n)
    (nonzero : n ≠ 0) : ¬ Eval p (allocate v k) m f () u g es := by
  intro run
  unfold allocate at run
  obtain ⟨_,next⟩ := loaded active run
  rw [if_neg (by decide : 1 ≠ 0)] at next
  obtain ⟨_,tail⟩ := loaded sent next
  rw [if_neg nonzero] at tail
  cases tail

private theorem successful (active : word v m 880 4 = some 1)
    (empty : word v m 7032 8 = some 0) (atIndex : word v m 6976 8 = some r) (ok : r ≠ 1)
    (run : Eval p (allocate v k) m f () u g es) :
    ∃ t tail, Updated v m t 7032 48 ∧ Eval p (withFresh v (finish v k)) t f () u g tail := by
  unfold allocate at run
  obtain ⟨_,next⟩ := loaded active run
  rw [if_neg (by decide : 1 ≠ 0)] at next
  obtain ⟨_,store⟩ := loaded empty next
  obtain ⟨t,e,w⟩ := LocalCHash.assign (x := 48) (LocalCHash.wordVisible empty)
    (LocalCHash.wordWritable empty) (by decide)
  rw [if_pos rfl,seq,assign,perform,if_pos w.allowed,chain] at store
  cases store with
  | access other after =>
    cases Option.some.inj (w.step.symm.trans other)
    rw [chain,w.memory] at after
    have h : Updated v m t 7032 48 := ⟨w.written,w.same⟩
    unfold attempt at after
    obtain ⟨_,tail⟩ := loaded ((h.keep (by decide)).wordAt atIndex) after
    rw [if_neg ok] at tail
    exact ⟨_,_,h,tail⟩

theorem necessary (active : word v m 880 4 = some 1)
    (empty : word v m 7032 8 = some 0) (atIndex : word v m 6976 8 = some r) (ok : r ≠ 1)
    (live : word v m 864 8 = some i) (run : Eval p (allocate v k) m f () u g es) :
    i < 80 ∧ ∀ j, j < 48 → m (8208+j) = .freed := by
  obtain ⟨t,_,request,tail⟩ := successful active empty atIndex ok run
  unfold withFresh at tail
  obtain ⟨_,branch⟩ := loaded ((request.keep (by decide)).wordAt live) tail
  split at branch
  · rename_i small
    refine ⟨small,?_⟩
    intro j hj
    rw [create,seq,seq,reserve,perform] at branch
    split at branch
    · rw [chain,chain] at branch
      cases branch with
      | access got _ =>
        have vacant := ((LocalCFrame.accesses got).2.2.2 (8208+j) (by
          simp only [inside,LocalCFrame.target]; omega)).1
        rw [← request.frame _ (by simp only [inside];omega)]
        cases h : t (8208+j) <;> simp [h,LocalCFrame.writable] at vacant ⊢
    · rw [chain,chain] at branch
      cases branch
  · cases branch

theorem full (active : word v m 880 4 = some 1)
    (empty : word v m 7032 8 = some 0) (atIndex : word v m 6976 8 = some r) (ok : r ≠ 1)
    (live : word v m 864 8 = some i) (exhausted : 80 ≤ i) :
    ¬ Eval p (allocate v k) m f () u g es :=
  fun run => Nat.not_lt.mpr exhausted (necessary active empty atIndex ok live run).1

theorem occupied (active : word v m 880 4 = some 1)
    (empty : word v m 7032 8 = some 0) (atIndex : word v m 6976 8 = some r) (ok : r ≠ 1)
    (live : word v m 864 8 = some i) (offset : j < 48) (taken : m (8208+j) ≠ .freed) :
    ¬ Eval p (allocate v k) m f () u g es :=
  fun run => taken ((necessary active empty atIndex ok live run).2 j offset)

run_cmd do
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``duplicate
  checkNativeProofAxioms ``necessary
  checkNativeProofAxioms ``full
  checkNativeProofAxioms ``occupied

end NativeProof.LocalCGrant
