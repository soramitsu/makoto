import LocalCCleanupPair

/-!
After the last drop and the return to the caller, no first-row input
is live. The journals still describe the releases, the spare bucket
range was never granted and there was no change to any bucket or owner.
The pointer representations left in dead descriptors are not followed.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible Byte evaluate accesses)
open LocalCPrepare (Same count used heap event Answer)
open LocalCAppend (Denied Returned Spare sameAnswer keepGrant)
open LocalCTableInit (Zero)
open LocalCTest (word)

structure Outcome (v : Visible) (z : Memory) (key val : List Byte) : Prop where
  table : Zero z 64 96
  owners : Zero z 256 608
  spare : Spare v z
  lookup : Answer v z key 0 1 1
  flag : word v z 216 8 = some 1
  request : word v z 7032 8 = some 48
  bucket : word v z 7040 8 = some 0
  outside : word v z 880 4 = some 0
  row : word v z 6960 8 = some 1
  live : word v z 864 8 = some 0
  serial : word v z 872 8 = some (count key val)
  drops : word v z 6984 8 = some (count key val)
  tick : word v z 888 8 = some (count key val + count key val)
  keyGone : key ≠ [] → Gone z (count key val) 0 key.length
  valGone : val ≠ [] → Gone z (count key val) (used 0 key) val.length

variable {v : Visible} {s m u z : Memory} {key val : List Byte} {total i n j : Nat}

theorem Gone.after (gone : Gone u total i n) (back : Returned v u z) :
    Gone z total i n := by
  refine ⟨gone.1.keep ?_ ?_,?_⟩
  · intro k hk
    exact back.same _ (by omega)
  · intro k hk
    exact back.same _ (by unfold event;omega)
  · intro k hk
    rw [back.same _ (by unfold heap;omega)]
    exact gone.2 k hk

theorem Gone.inaccessible (gone : Gone z total i n) (lt : j < n) :
    evaluate z (.load (heap i+j) 1) = none ∧
    evaluate z (.release (heap i+j) 1) = none := by
  constructor
  · cases step : evaluate z (.load (heap i+j) 1) with
    | none => rfl
    | some e =>
      obtain ⟨b,ok⟩ := (accesses step).2.2.1 (heap i+j)
        (by simp [LocalCFrame.source,LocalCFrame.inside])
      rw [gone.2 j lt] at ok
      cases ok
  · cases step : evaluate z (.release (heap i+j) 1) with
    | none => rfl
    | some e =>
      have ok := ((accesses step).2.2.2 (heap i+j)
        (by simp [LocalCFrame.target,LocalCFrame.inside])).1
      rw [gone.2 j lt] at ok
      cases ok

theorem Finished.table (done : Finished v m u key val) (fail : Denied v s m key val) :
    Zero u 64 96 := by
  intro j hj
  rw [done.frame _ (.inl (by omega))]
  exact fail.table j hj

theorem Finished.inputs (done : Finished v m u key val) (fail : Denied v s m key val) :
    Answer v u key 0 1 1 ∧ word v u 7032 8 = some 48 ∧ word v u 6976 8 = some 1 := by
  have keep {a n : Nat} (h : a+n ≤ 864 ∨ (6960 ≤ a ∧ a+n ≤ 6984) ∨
      (6992 ≤ a ∧ a+n ≤ 7048)) : Same m u a n :=
    fun _ _ => done.frame _ (by unfold Kept;omega)
  exact ⟨sameAnswer fail.lookup (keep (by decide)),(keep (by decide)).wordAt fail.request,
    (keep (by decide)).wordAt fail.attempt⟩

theorem outcome (fail : Denied v s m key val) (done : Finished v m u key val)
    (back : Returned v u z) : Outcome v z key val ∧
      ∀ i, i < count key val → Same m z (event i) 32 := by
  have kept {a n : Nat} (h : a+n ≤ 880 ∨ 884 ≤ a) : Same u z a n :=
    fun _ _ => back.same _ (by omega)
  have fixed {a n : Nat} (h : a+n ≤ 864 ∨ (6992 ≤ a ∧ a+n ≤ 7048) ∨ 8208 ≤ a) :
      Same m z a n := Same.trans (u := u) (fun _ _ => done.frame _ (by unfold Kept;omega))
        (kept (by omega))
  have live := done.state.live
  rw [Nat.sub_self] at live
  refine ⟨⟨?_,?_,keepGrant fail.grant (fixed (by decide)),sameAnswer fail.lookup (fixed (by decide)),
    (fixed (by decide)).wordAt fail.flag,(fixed (by decide)).wordAt fail.request,
    (fixed (by decide)).wordAt fail.bucket,back.outside,(kept (by decide)).wordAt done.state.row,
    (kept (by decide)).wordAt live,(kept (by decide)).wordAt done.state.serial,
    (kept (by decide)).wordAt done.state.drops,(kept (by decide)).wordAt done.state.tick,
    fun ne => Gone.after (done.keyGone ne) back,fun ne => Gone.after (done.valGone ne) back⟩,?_⟩
  · exact fun j hj => (fixed (a := 64) (n := 96) (by decide) j hj).trans (fail.table j hj)
  · exact fun j hj => (fixed (a := 256) (n := 608) (by decide) j hj).trans (fail.owners j hj)
  · exact fun i hi => (done.history i hi).trans (kept (by unfold event;omega))

run_cmd do
  checkNativeProofAxioms ``Gone.after
  checkNativeProofAxioms ``Gone.inaccessible
  checkNativeProofAxioms ``Finished.table
  checkNativeProofAxioms ``Finished.inputs
  checkNativeProofAxioms ``outcome

end NativeProof.LocalCCleanup
