import LocalCAppendInsert
import LocalCCommitIDs
import LocalCAppendChecks

/-!
Refusal at the first bucket request stops at the entrance to the
generated drop path. Reassigning the null pointer is a retained store.
It restores the same initialized bytes, so only request differs at this
point. Both input allocations are still live.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte inside window value)
open LocalCEvaluation (Eval Policy Files Event)
open LocalCPrepare (Answer Run Same zeroWord)
open LocalCHash (load perform)
open LocalCTest (word)

structure Denied (v : Visible) (m t : Memory) (key val : List Byte) : Prop
    extends Arguments v t key val 1 where
  lookup : Answer v t key 0 1 1
  active : word v t 880 4 = some 1
  request : word v t 7032 8 = some 48
  bucket : word v t 7040 8 = some 0
  frame : ∀ j, j < 7032 ∨ 7040 ≤ j → t j = m j

variable {v : Visible} {m t u : Memory} {a x : Nat} {key val : List Byte}

theorem sameWord (before : word v m a 8 = some x) (after : word v t a 8 = some x) :
    Same m t a 8 := by
  intro j hj
  obtain ⟨b,old⟩ := (LocalCBucketEnd.initializedWord before).1 j hj
  obtain ⟨c,new⟩ := (LocalCBucketEnd.initializedWord after).1 j hj
  have eq := (LocalCCommit.original after).trans (LocalCCommit.original before).symm
  have item := congrArg (fun xs => xs[j]?) eq
  simp [window,hj,old,new,value] at item
  rw [old,new,item]

theorem denied (p : Policy) (rev : Bool) (call : Call v m key val 1) :
    ∃ t, Run v p (generated v rev) m t ∧ Denied v m t key val := by
  obtain ⟨u,t,run,charge,reset,request,bucket,_,_⟩ := refused p rev call
  obtain ⟨lo,hi⟩ := targetBound key
  have old : word v m (target key) 8 = some 0 :=
    zeroWord (call.args.counts.s.pub (by omega)) (LocalCEntry.zeroPart call.args.table lo (by omega))
  have kept := sameWord old reset.got
  have frame (j : Nat) (far : j < 7032 ∨ 7040 ≤ j) : t j = m j := by
    by_cases touches : inside ⟨target key,8⟩ j
    · simp only [inside] at touches
      simpa only [Nat.add_sub_of_le touches.1] using kept (j-target key) (by omega)
    exact (reset.frame j touches).trans (charge.frame j (by simp only [inside];omega))
  have same : Preserved m t := by
    intro j h
    apply frame
    omega
  have active : Same m t 880 4 := fun _ _ => frame _ (by omega)
  exact ⟨t,run,call.args.after (charge.map.trans reset.map) same,
    sameAnswer call.lookup (fun _ _ => frame _ (by omega)),active.wordAt call.active,
    request,bucket,frame⟩

private theorem ranLoad {p : Policy} {f g : Files} {es : List Event}
    {k : Nat → LocalCImages.Code} {n : Nat}
    (got : word v t a n = some x) (run : Eval p (load v a n k) t f () u g es) :
    ∃ tail, Eval p (k x) t f () u g tail := by
  obtain ⟨pub,step,same,val⟩ := LocalCHash.wordLoad got
  rw [load,perform,if_pos pub] at run
  cases run with
  | access also next =>
    cases Option.some.inj (step.symm.trans also)
    simp only [same,val] at next
    exact ⟨_,next⟩

theorem Denied.rejected {p : Policy} {f g : Files} {es : List Event}
    (h : Denied v m t key val) : ¬ Eval p (refusedAt v (tags true).1) t f () u g es := by
  intro run
  unfold refusedAt at run
  obtain ⟨_,next⟩ := ranLoad h.lookup.growth run
  rw [if_neg (by decide : 1 ≠ 0)] at next
  obtain ⟨_,tail⟩ := ranLoad h.attempt next
  rw [if_pos rfl,if_neg (by decide : (tags true).1 ≠ 1)] at tail
  cases tail

run_cmd do
  checkNativeProofAxioms ``sameWord
  checkNativeProofAxioms ``denied
  checkNativeProofAxioms ``Denied.rejected

end NativeProof.LocalCAppend
