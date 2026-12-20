import LocalCSecondDispatch
import LocalCSecondGrantPush
import LocalCAppendRollback

/-!
The allocation code consumes one request on both paths. Success writes
the actual arguments to the new bucket. Failure reassigns the original
null pointer and reaches the pair destructor with both inputs intact.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte inside)
open LocalCPrepare (Same count Command Run zeroWord Untouched block event)
open LocalCAppend (generated target targetBound storeInserts sameWord)
open LocalCSecondGrant (granted afterPush refusedRun Pushed)
open LocalCTableInit (Zero)
open LocalCEvaluation (Policy)
open LocalCTest (word)

abbrev Push (v : Visible) (m t : Memory) (base a b : Nat) (key val : List Byte) :=
  Pushed v m t (count key val) (base+count key val) (target key) (pair a b key val)

structure Denied (v : Visible) (m t : Memory) : Prop where
  stat : LocalCPrepare.Static v t
  request : word v t 7032 8 = some 48
  bucket : word v t 7040 8 = some 0
  frame : ∀ j, j < 7032 ∨ 7040 ≤ j → t j = m j

variable {v : Visible} {m t : Memory} {base a b : Nat} {c : Command} {key val : List Byte}

theorem inserted (p : Policy) (rev : Bool) (call : Call v m base a b c)
    (bound : base ≤ 2) (ins : c.insert = 1) (ok : c.refused ≠ 1) :
    ∃ t, Run v p (generated v rev) m t ∧ Push v m t base a b c.key c.val := by
  have idx := limit c.key c.val
  obtain ⟨u,alloc,grant⟩ := granted p call.registry.ids.counts idx (by omega)
    call.active call.clear call.attempt ok call.spare
  obtain ⟨lo,hi⟩ := targetBound c.key
  have empty : Zero u (target c.key) 24 := by
    intro j hj
    rw [alloc.frame _ (by unfold Untouched block event;omega) (by omega) (by omega)]
    exact LocalCEntry.zeroPart call.table lo hi j hj
  obtain ⟨t,ran,child⟩ := LocalCEntry.appended (d := 8208) (bs := pair a b c.key c.val) p
    alloc.counts.stat (by omega) empty (by decide) (by omega)
    (by rw [width];exact call.spare.exposed) (by rw [width];exact alloc.space)
  refine ⟨t,prepareRequest p rev call ins ?_,afterPush alloc idx ⟨lo,hi⟩ child (width ..)⟩
  apply grant (storeInserts v _ _)
  exact ran

theorem denied (p : Policy) (rev : Bool) (call : Call v m base a b c)
    (ins : c.insert = 1) (fail : c.refused = 1) :
    ∃ t, Run v p (generated v rev) m t ∧ Denied v m t := by
  have counts := call.registry.ids.counts
  have attempt := call.attempt
  rw [fail] at attempt
  obtain ⟨u,charge,deny⟩ := refusedRun p counts call.active call.clear attempt
  obtain ⟨lo,hi⟩ := targetBound c.key
  have stat := counts.stat.after charge.map
  obtain ⟨t,reset,w⟩ := LocalCPrepare.assigned p stat (a := target c.key) (x := 0)
    (by omega) (by decide)
  have old : word v m (target c.key) 8 = some 0 :=
    zeroWord (counts.stat.pub (by omega)) (LocalCEntry.zeroPart call.table lo (by omega))
  have kept := sameWord old w.got
  have frame (j : Nat) (far : j < 7032 ∨ 7040 ≤ j) : t j = m j := by
    by_cases touches : inside ⟨target c.key,8⟩ j
    · simp only [inside] at touches
      simpa only [Nat.add_sub_of_le touches.1] using kept (j-target c.key) (by omega)
    exact (w.frame j touches).trans (charge.frame j (by simp only [inside];omega))
  have id : Same m t 7040 8 := fun _ _ => frame _ (by omega)
  refine ⟨t,prepareRequest p rev call ins ?_,stat.after w.map,(w.keep (by omega)).wordAt charge.got,
    id.wordAt call.bucket,frame⟩
  apply deny (storeInserts v _ _)
  exact reset

theorem pushSame (h : Push v m t base a b key val) {addr n : Nat}
    (range : addr+n ≤ 64 ∨ (160 ≤ addr ∧ addr+n ≤ 864) ∨
      (880 ≤ addr ∧ addr+n ≤ 888) ∨ (4384 ≤ addr ∧ addr+n ≤ 4400) ∨
      (6960 ≤ addr ∧ addr+n ≤ 7032) ∨ (7048 ≤ addr ∧ addr+n ≤ 8208)) :
    Same m t addr n := by
  have idx := limit key val
  have bound := targetBound key
  intro j hj
  apply h.frame <;> (try simp only [Untouched,block,event]) <;> omega

run_cmd do
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``denied
  checkNativeProofAxioms ``pushSame

end NativeProof.LocalCSecond
