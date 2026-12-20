import LocalCAppendInsert
import LocalCAppendChecks
import LocalCAppendPersist

/-!
From lookup_end to the public reply. The key, value and bucket
registration come from the same run and the same allocation.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare (Same Run Answer count Mapped)
open LocalCTableInit (Zero)
open LocalCLookupIO (seq)

variable {v : Visible} {m u t w : Memory} {key val : List Byte} {r : Nat}

theorem Added.stable (h : Added v m u t key val) : Stable u t := by
  have b := targetBound key
  intro j hj
  apply h.child.frame <;> simp only [inside] <;> omega

theorem Added.details (h : Added v m u t key val) (call : Call v m key val r) :
    Persistent v t key val r := persist call h.allocation h.child.map h.stable

structure Sent (v : Visible) (m u t w : Memory) (key val : List Byte) (r : Nat) : Prop where
  call : Call v m key val r
  added : Added v m u t key val
  result : Returned v t w

theorem Sent.stable (h : Sent v m u t w key val r) : Stable u w :=
  fun j hj => (h.result.same j (by omega)).trans (h.added.stable j hj)

theorem Sent.details (h : Sent v m u t w key val r) : Persistent v w key val r :=
  persist h.call h.added.allocation (h.added.child.map.trans h.result.mapped) h.stable

theorem Sent.owners (h : Sent v m u t w key val r) : Zero w 256 608 := by
  have b := targetBound key
  intro j hj
  rw [h.result.same _ (by omega),h.added.child.frame,grantFrame h.call h.added.allocation _ (by omega)]
  · exact h.call.args.owners j hj
  all_goals simp only [inside] <;> omega

def execute (v : Visible) (rev : Bool) :=
  seq (setup v) (seq (generated v rev) (finish v))

theorem executed (p : Policy) (rev : Bool) (answer : Answer v m key 0 1 1)
    (args : Arguments v m key val r) (ok : r ≠ 1) :
    ∃ s u t w, Run v p (execute v rev) m w ∧ Sent v s u t w key val r := by
  obtain ⟨s,before,call⟩ := setupRun p args answer
  obtain ⟨u,t,run,added⟩ := inserted p rev call ok
  have facts := added.details call
  obtain ⟨w,reset,post,returned⟩ := completed p facts.counts.s facts.lookup facts.request facts.attempt ok
  exact ⟨s,u,t,w,before.thenDo (run.thenDo (reset.thenDo post)),call,added,returned⟩

run_cmd do
  checkNativeProofAxioms ``Added.stable
  checkNativeProofAxioms ``Added.details
  checkNativeProofAxioms ``Sent.stable
  checkNativeProofAxioms ``Sent.details
  checkNativeProofAxioms ``Sent.owners
  checkNativeProofAxioms ``executed

end NativeProof.LocalCAppend
