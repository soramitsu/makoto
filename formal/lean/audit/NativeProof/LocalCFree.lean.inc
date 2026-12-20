import LocalCFreeCount

/-!
The final registry slot is either the first slot itself or a disjoint
slot. Use the snapshot semantics for the named 36 bytes of Block.
The four tail padding bytes are outside this projection. A release
changes just the selected payload and invalidates every byte in it.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible Cell inside evaluate install permit plan writable window)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Same Run block)
open LocalCMove (Readable Valid primitive effect)
open LocalCHash (perform performInserts)
open LocalCLookupIO (publicLoad)

def compact (v : Visible) (k : Nat) :=
  perform v (.move (block 0) (block k) 36 true) (fun _ => .done ())

def release (v : Visible) (ptr n : Nat) :=
  perform v (.release ptr n) (fun _ => .done ())

structure Compacted (v : Visible) (m u : Memory) (k : Nat) : Prop where
  s : Static v u
  copy : ∀ j, j < 36 → u (block 0+j) = m (block k+j)
  frame : ∀ j, (j < 896 ∨ 932 ≤ j) → u j = m j

structure Released (v : Visible) (m u : Memory) (ptr n : Nat) : Prop where
  s : Static v u
  freed : ∀ j, j < n → u (ptr+j) = .freed
  frame : ∀ j, (j < ptr ∨ ptr+n ≤ j) → u j = m j

variable {v : Visible} {m u : Memory} {k ptr n : Nat}

theorem compactInserts (v : Visible) (k : Nat) :
    Inserts v (compact v k) (compact v k) := performInserts fun _ => .done

theorem releaseInserts (v : Visible) (ptr n : Nat) :
    Inserts v (release v ptr n) (release v ptr n) := performInserts fun _ => .done

theorem compacted (p : Policy) (s : Static v m) (small : k ≤ 1)
    (src : Readable m (block k) 36) :
    ∃ u, Run v p (compact v k) m u ∧ Compacted v m u k := by
  have bound : block k + 36 ≤ 8192 := by unfold block;omega
  have valid : Valid v m (block 0) (block k) 36 true :=
    ⟨s.pub (by omega),s.pub (by decide),src,s.space (by decide),(fun h => by cases h),
      (by unfold block;omega),by decide,by omega,by decide,by decide⟩
  have step := primitive valid
  let a := LocalCFrame.Action.move (block 0) (block k) 36 true
  let e := effect m (block 0) (block k) 36 true
  let u := install m a e
  have pub : permit v .program a = true := Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp (publicLoad valid.source)).1,
      (Bool.and_eq_true_iff.mp (publicLoad valid.target)).1⟩
  have copy (j : Nat) (hj : j < 36) : u (block 0+j) = m (block k+j) := by
    obtain ⟨_,old,new⟩ := (LocalCFrame.snapshot step).2 j hj
    exact new.trans old.symm
  have same (j : Nat) (away : j < 896 ∨ 932 ≤ j) : u j = m j := by
    have outside : ¬ inside (LocalCFrame.target a) j := by
      change ¬(896 ≤ j ∧ j < 932)
      omega
    simp only [u,install,if_neg outside]
  refine ⟨u,⟨compactInserts ..,[.access a e],?_⟩,⟨s.visible,?_⟩,copy,same⟩
  · intro f
    change LocalCEvaluation.Eval p (perform v a (fun _ => .done ())) m f () u f _
    rw [perform,if_pos pub]
    exact .access step .done
  · intro i hi
    by_cases hit : 896 ≤ 0+i ∧ 0+i < 932
    · have cell := copy (0+i-896) (by omega)
      change u (896+(0+i-896)) = _ at cell
      rw [Nat.add_sub_of_le hit.1] at cell
      rw [cell]
      exact s.space bound (0+i-896) (by omega)
    rw [same _ (by omega)]
    exact s.writable _ hi

theorem released (p : Policy) (s : Static v m) (base : 8192 ≤ ptr) (last : ptr+n ≤ 8208)
    (payload : Readable m ptr n) :
    ∃ u, Run v p (release v ptr n) m u ∧ Released v m u ptr n := by
  let a := LocalCFrame.Action.release ptr n
  let e := plan a []
  let u := install m a e
  have pub : permit v .program a = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mp (publicLoad (s.pub last))).1⟩
  have valid : (window m ⟨ptr,n⟩).all (writable a) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    obtain ⟨b,got⟩ := payload j (List.mem_range.mp hj)
    simp [writable,a,got]
  have step : evaluate m a = some e := by
    simp [evaluate,LocalCFrame.legal,LocalCFrame.source,LocalCFrame.target,
      show (window m ⟨ptr,n⟩).all (writable (.release ptr n)) = true from valid,
      a,e,plan]
    simp [window]
  have same (j : Nat) (away : j < ptr ∨ ptr+n ≤ j) : u j = m j := by
    have outside : ¬ inside (LocalCFrame.target a) j := by
      change ¬(ptr ≤ j ∧ j < ptr+n)
      omega
    simp only [u,install,if_neg outside]
  refine ⟨u,⟨releaseInserts ..,[.access a e],?_⟩,⟨s.visible,?_⟩,?_,same⟩
  · intro f
    change LocalCEvaluation.Eval p (perform v a (fun _ => .done ())) m f () u f _
    rw [perform,if_pos pub]
    exact .access step .done
  · intro i hi
    rw [same _ (by omega)]
    exact s.writable _ hi
  · intro j hj
    simp [u,install,inside,LocalCFrame.target,e,a,plan,hj]

run_cmd do
  checkNativeProofAxioms ``compactInserts
  checkNativeProofAxioms ``releaseInserts
  checkNativeProofAxioms ``compacted
  checkNativeProofAxioms ``released

end NativeProof.LocalCCleanup

/-!
For the first payload dropped on refusal, b points to slot zero.
Move the last block before releasing the saved pointer. Exactly
one prefix decrement selects the source slot. An immediate second
release of any nonempty retired payload is impossible.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible inside evaluate accesses)
open LocalCPrepare (Static Run Same block)
open LocalCEvaluation (Policy Inserts Eval Files Event)
open LocalCTest (word)
open LocalCMove (Readable)
open LocalCLookupIO (seq)

def retire (v : Visible) (ptr n : Nat) :=
  pop v fun k => seq (compact v k) (release v ptr n)

theorem retireInserts (v : Visible) (ptr n : Nat) :
    Inserts v (retire v ptr n) (retire v ptr n) :=
  popInserts fun _ => LocalCHash.joinInserts (compactInserts ..) (releaseInserts ..)

structure Retired (v : Visible) (m u : Memory) (ptr n k : Nat) : Prop where
  s : Static v u
  live : word v u 864 8 = some k
  copy : ∀ j, j < 36 → u (block 0+j) = m (block k+j)
  freed : ∀ j, j < n → u (ptr+j) = .freed
  frame : ∀ j, (j < 864 ∨ 872 ≤ j) → (j < 896 ∨ 932 ≤ j) →
    (j < ptr ∨ ptr+n ≤ j) → u j = m j

variable {v : Visible} {m u t : Memory} {k ptr n : Nat}

theorem retired (p : Policy) (s : Static v m) (live : word v m 864 8 = some (k+1))
    (small : k ≤ 1) (src : Readable m (block k) 36)
    (base : 8192 ≤ ptr) (last : ptr+n ≤ 8208) (len : 0 < n)
    (payload : Readable m ptr n) :
    ∃ u, Run v p (retire v ptr n) m u ∧ Retired v m u ptr n k := by
  obtain ⟨a,update,step⟩ := popped p live small
  have old : Same m a (block k) 36 := update.keep (by unfold block; omega)
  obtain ⟨b,move,done⟩ := compacted p (s.after update.map) small (old.live src)
  have data : Same m b ptr n := (update.keep (by omega)).trans
    (fun _ _ => done.frame _ (by omega))
  obtain ⟨u,drop,gone⟩ := released p done.s base last (data.live payload)
  have kept : Same a u 864 8 := fun i hi =>
    (gone.frame _ (by omega)).trans (done.frame _ (by omega))
  refine ⟨u,?_,gone.s,kept.wordAt update.got,?_,gone.freed,?_⟩
  · unfold retire
    apply step
    · exact fun _ => LocalCHash.joinInserts (compactInserts ..) (releaseInserts ..)
    exact move.thenDo drop
  · intro j hj
    rw [gone.frame _ (by unfold block; omega),done.copy j hj,old j hj]
  · intro j count slot bytes
    rw [gone.frame _ bytes,done.frame _ slot,update.frame _ (by simp only [inside]; omega)]

theorem Retired.noRelease (h : Retired v m u ptr n k) (len : 0 < n) :
    evaluate u (.release ptr n) = none := by
  cases step : evaluate u (.release ptr n) with
  | none => rfl
  | some e =>
    have live := ((accesses step).2.2.2 (ptr+0) (by
      simp only [inside,LocalCFrame.target];omega)).1
    rw [h.freed 0 len] at live
    cases live

theorem Retired.noRepeat {p : Policy} {f g : Files} {es : List Event}
    (h : Retired v m u ptr n k) (len : 0 < n) :
    ¬ Eval p (release v ptr n) u f () t g es := by
  intro run
  rw [release,LocalCHash.perform] at run
  split at run
  · cases run with
    | access got _ => rw [h.noRelease len] at got; cases got
  · cases run

run_cmd do
  checkNativeProofAxioms ``retireInserts
  checkNativeProofAxioms ``retired
  checkNativeProofAxioms ``Retired.noRelease
  checkNativeProofAxioms ``Retired.noRepeat

end NativeProof.LocalCCleanup
