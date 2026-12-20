import LocalCAppendGrow
import LocalCAppendCall
import LocalCDispatch
import LocalCGrant

/-!
Feed the actual generated pair to the selected bucket. The null
continuation reaches the pointer assignment with the original pointer
and stops at the entrance to drop. Only the successful branch writes
the capacity, entry and length. The allocation is absent from the
assumptions about the post-state.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Run count assign assignInserts Updated Same)
open LocalCEntry (cell Written zeroPart appended)
open LocalCGrant (allocate allocateInserts Success)
open LocalCImages (Code)
open LocalCEvaluation (Policy Inserts)
open LocalCTableInit (Zero)
open LocalCHash (bucket)
open LocalCTest (word)

def store (v : Visible) (a : Nat) (bs : List Byte) (ptr : Nat) : Code :=
  if ptr = 0 then assign v a 0 else LocalCEntry.append v a ptr bs

def push (v : Visible) (a : Nat) (bs : List Byte) :=
  grow v a (allocate v (store v a bs))

def generated (v : Visible) (rev : Bool) := LocalCDispatch.ordered v rev (push v)

def target (key : List Byte) := cell (bucket key).val

variable {v : Visible} {m u t : Memory} {key val : List Byte} {r : Nat}

theorem targetBound (key : List Byte) : 64 ≤ target key ∧ target key + 24 ≤ 160 := by
  have := (bucket key).isLt
  unfold target cell
  omega

theorem storeInserts (v : Visible) (a : Nat) (bs : List Byte) (ptr : Nat) :
    Inserts v (store v a bs ptr) (store v a bs ptr) := by
  unfold store
  split
  · exact assignInserts ..
  · exact appendInserts ..

theorem pushInserts (v : Visible) (a : Nat) (bs : List Byte) :
    Inserts v (push v a bs) (push v a bs) :=
  growInserts (allocateInserts (storeInserts v a bs))

theorem prepareRequest (p : Policy) (rev : Bool) (call : Call v m key val r)
    (rest : Run v p (allocate v (store v (target key) (LocalCDispatch.pair key val))) m u) :
    Run v p (generated v rev) m u := by
  obtain ⟨lo,hi⟩ := targetBound key
  have empty : Zero m (target key) 24 := zeroPart call.args.table lo hi
  exact LocalCDispatch.runOrder p rev call.args.counts.s call.args.flag call.args.left
    call.args.right call.args.table (pushInserts v)
    (requested (a := target key) call.args.counts.s (by omega) empty rest)

theorem grantFrame (call : Call v m key val r) (success : Success v m u (count key val))
    (j : Nat) (h : j < 864 ∨ (6960 ≤ j ∧ j < 7032)) : u j = m j := by
  have bound := call.args.bound
  apply success.frame
  · unfold LocalCPrepare.Untouched LocalCPrepare.block LocalCPrepare.event
    omega
  all_goals omega

structure Added (v : Visible) (m u t : Memory) (key val : List Byte) : Prop where
  allocation : Success v m u (count key val)
  child : Written v u t (target key) 8208 8208 (LocalCDispatch.pair key val)

theorem inserted (p : Policy) (rev : Bool) (call : Call v m key val r) (ok : r ≠ 1) :
    ∃ u t, Run v p (generated v rev) m t ∧ Added v m u t key val := by
  obtain ⟨u,alloc,grant⟩ := LocalCGrant.granted p call.args.counts call.args.bound
    call.active call.clear call.args.attempt ok call.args.grant
  obtain ⟨lo,hi⟩ := targetBound key
  have empty : Zero u (target key) 24 := by
    intro j hj
    rw [grantFrame call alloc _ (by omega)]
    exact zeroPart call.args.table lo hi j hj
  obtain ⟨t,ran,child⟩ := appended (d := 8208) (bs := LocalCDispatch.pair key val) p
    alloc.counts.s (by omega) empty (by decide) (by omega)
    (by rw [LocalCDispatch.width];exact call.args.grant.exposed)
    (by rw [LocalCDispatch.width];exact alloc.space)
  refine ⟨u,t,prepareRequest p rev call ?_,alloc,child⟩
  apply grant (storeInserts v _ _)
  exact ran

theorem refused (p : Policy) (rev : Bool) (call : Call v m key val 1) :
    ∃ u t, Run v p (generated v rev) m t ∧ Updated v m u 7032 48 ∧
      Updated v u t (target key) 0 ∧ word v t 7032 8 = some 48 ∧
      word v t 7040 8 = some 0 ∧ LocalCPrepare.Counts v t (count key val) ∧ Spare v t := by
  obtain ⟨u,w,deny⟩ := LocalCGrant.refusedRun p call.args.counts call.active call.clear call.args.attempt
  obtain ⟨lo,hi⟩ := targetBound key
  have s := call.args.counts.s.after w.map
  obtain ⟨t,reset,z⟩ := LocalCPrepare.assigned p s (a := target key) (x := 0) (by omega) (by decide)
  have keep {a n : Nat} (low : 160 ≤ a) (high : a+n ≤ 7032 ∨ 7040 ≤ a) : Same m t a n :=
    (w.keep (by omega)).trans (z.keep (by omega))
  refine ⟨u,t,prepareRequest p rev call ?_,w,z,(z.keep (by omega)).wordAt w.got,
    (keep (by decide) (by decide)).wordAt call.bucket,⟨s.after z.map,
    (keep (by decide) (by decide)).wordAt call.args.counts.live,
    (keep (by decide) (by decide)).wordAt call.args.counts.serial,
    (keep (by decide) (by decide)).wordAt call.args.counts.tick⟩,
    keepGrant call.args.grant (keep (by decide) (by decide))⟩
  apply deny (storeInserts v _ _)
  exact reset

run_cmd do
  checkNativeProofAxioms ``targetBound
  checkNativeProofAxioms ``storeInserts
  checkNativeProofAxioms ``pushInserts
  checkNativeProofAxioms ``prepareRequest
  checkNativeProofAxioms ``grantFrame
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``refused

end NativeProof.LocalCAppend
