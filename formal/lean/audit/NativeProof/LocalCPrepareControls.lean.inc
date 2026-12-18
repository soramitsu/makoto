import LocalCPrepareEntry

/-!
Failure controls for the input prefix. Retained accesses can block even
when Ready holds, so the operational controls exclude every completed
evaluation, with arbitrary final memory, streams and retained events.
The owner control concerns admission after the pair of reads.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Eval Policy Files Event chain)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCHash (perform load bucket)
open LocalCLookupIO (seq)
open LocalCEntry (x)

variable {v : Visible} {p : Policy} {m u : Memory} {f g : Files}
  {es : List Event} {a n j i id dst flag : Nat} {bs key val : List Byte}

private theorem ranLoad {k : Nat → Code} {b : Nat}
    (got : word v m a n = some b) (run : Eval p (load v a n k) m f () u g es) :
    ∃ tail, Eval p (k b) m f () u g tail := by
  obtain ⟨pub,step,same,value⟩ := LocalCHash.wordLoad got
  rw [load,perform,if_pos pub] at run
  cases run with
  | access also next =>
    cases Option.some.inj (step.symm.trans also)
    simp only [same,value] at next
    exact ⟨_,next⟩

private theorem ranLeft {q r : Code} (run : Eval p (seq q r) m f () u g es) :
    ∃ t h tail, Eval p q m f () t h tail := by
  unfold seq at run
  induction q generalizing m f es with
  | done x => cases x; exact ⟨_,_,_,.done⟩
  | stop => rw [chain] at run; cases run
  | access _ _ ih =>
    rw [chain] at run
    cases run with
    | access got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.access got first⟩
  | probe _ _ ih =>
    rw [chain] at run
    cases run with
    | probe got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.probe got first⟩
  | send _ _ _ _ ih =>
    rw [chain] at run
    cases run with
    | send got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.send got first⟩
  | forward _ _ _ _ _ _ ih =>
    rw [chain] at run
    cases run with
    | forward got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.forward got first⟩
  | log _ _ _ _ _ _ ih =>
    rw [chain] at run
    cases run with
    | log got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.log got first⟩

theorem blockedGrant (offset : j < n) (taken : m (a+j) ≠ .freed) :
    ¬ Eval p (reserve v a n) m f () u g es := by
  intro run
  rw [reserve,perform] at run
  split at run
  · cases run with
    | access got _ =>
      have ok := ((LocalCFrame.accesses got).2.2.2 (a+j) (by
        simp [LocalCFrame.inside,LocalCFrame.target,offset])).1
      cases h : m (a+j) <;> simp [h,LocalCFrame.writable] at ok taken
  · cases run

theorem rejectedInput {inside : Nat} (got : word v m 880 4 = some inside)
    (bad : inside ≠ 0 ∨ 8 < bs.length) :
    ¬ Eval p (readInput v i id dst bs) m f () u g es := by
  intro run
  unfold readInput at run
  obtain ⟨_,next⟩ := ranLoad got run
  rw [if_neg (by omega)] at next
  cases next

private theorem reachedFresh (outside : word v m 880 4 = some 0)
    (nonempty : bs ≠ []) (run : Eval p (readInput v i id dst bs) m f () u g es) :
    ∃ t h tail, Eval p (fresh v (heap i) bs.length) m f () t h tail := by
  unfold readInput at run
  obtain ⟨_,next⟩ := ranLoad outside run
  split at next
  · rw [beforeFill,if_neg nonempty] at next
    exact ranLeft next
  · cases next

theorem fullRegistry (outside : word v m 880 4 = some 0) (nonempty : bs ≠ [])
    (live : word v m 864 8 = some n) (full : 80 ≤ n) :
    ¬ Eval p (readInput v i id dst bs) m f () u g es := by
  intro run
  obtain ⟨_,_,_,call⟩ := reachedFresh outside nonempty run
  rw [fresh,if_neg (Nat.ne_of_gt (List.length_pos_iff.mpr nonempty))] at call
  obtain ⟨_,next⟩ := ranLoad live call
  rw [if_neg (Nat.not_lt.mpr full)] at next
  cases next

theorem reusedInputGrant (outside : word v m 880 4 = some 0)
    (live : word v m 864 8 = some n) (offset : j < bs.length)
    (taken : m (heap i+j) ≠ .freed) :
    ¬ Eval p (readInput v i id dst bs) m f () u g es := by
  intro run
  have ne : bs.length ≠ 0 := by omega
  obtain ⟨_,_,_,call⟩ := reachedFresh outside (List.length_pos_iff.mp (Nat.pos_of_ne_zero ne)) run
  rw [fresh,if_neg ne] at call
  obtain ⟨_,next⟩ := ranLoad live call
  split at next
  · obtain ⟨_,_,_,grant⟩ := ranLeft next
    exact blockedGrant offset taken grant
  · cases next

theorem poisonedOwner (pairRun : Pair v m u flag key val) (lo : 8 ≤ j) (hi : j < 24)
    (bad : ∀ b, m (LocalCEntry.chain (bucket key).val+j) ≠ .byte b) :
    ¬ LocalCLookup.Entry v u x := by
  intro entry
  have table := entry.table
  rw [pairRun.input.slot] at table
  have same := pairRun.frame.owners (bucket key).isLt j hi
  suffices valid : ∃ b, u (LocalCEntry.chain (bucket key).val+j) = .byte b by
    obtain ⟨b,ok⟩ := valid
    exact bad b (same.symm.trans ok)
  · by_cases small : j < 16
    · have ok := (LocalCBucketEnd.initializedWord table.length).1 (j-8) (by omega)
      rw [show LocalCEntry.chain (bucket key).val+j =
          LocalCEntry.chain (bucket key).val+8+(j-8) by omega]
      exact ok
    · have ok := (LocalCBucketEnd.initializedWord table.cap).1 (j-16) (by omega)
      rw [show LocalCEntry.chain (bucket key).val+j =
          LocalCEntry.chain (bucket key).val+16+(j-16) by omega]
      exact ok

run_cmd do
  checkNativeProofAxioms ``blockedGrant
  checkNativeProofAxioms ``rejectedInput
  checkNativeProofAxioms ``fullRegistry
  checkNativeProofAxioms ``reusedInputGrant
  checkNativeProofAxioms ``poisonedOwner

end NativeProof.LocalCPrepare
