import LocalCSnapshotFinish

/-!
Count actual retained actions, independent of the byte projections.
Only the three zero stores can change memory. Every load ends before
the first input address. Thus even an input which has just been freed
cannot supply bytes to a snapshot operation.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte Action)
open LocalCEvaluation (Policy Event)
open LocalCPrepare (count used)
open LocalCHash (write)

def onStderr : Event → Bool
  | .access .. => false
  | .output d _ _ => d == 3

def localRead : Action → Bool
  | .load addr n => decide (addr+n ≤ 8192)
  | _ => true

def changes : Action → Bool
  | .load .. => false
  | _ => true

def Accounting (es : List Event) (n : Nat) :=
  es.countP onStdout = 18 ∧ es.countP onStderr = 27+3*n ∧
  es.length = 79+17*n ∧ (es.filterMap operation).length = 34+14*n ∧
  (es.filterMap operation).all localRead = true ∧
  (es.filterMap operation).filter changes = [write 6984 0,write 888 0,write 4384 0]

set_option maxHeartbeats 1000000 in
theorem Completed.accounting {v : Visible} {p : Policy} {m z : Memory} {es : List Event}
    {key val : List Byte} (done : Completed v p m z key val es) :
    Accounting (snapshotEvents m ++ es) (count key val) := by
  obtain ⟨u,t,a,b,c,_,rfl⟩ := done.trace
  have cases : count key val = 0 ∨ count key val = 1 ∨ count key val = 2 := by
    cases key <;> cases val <;> simp [count,used]
  unfold suffix LocalCArena.events
  rcases cases with h | h | h <;> rw [h] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

run_cmd checkNativeProofAxioms ``Completed.accounting

end NativeProof.LocalCSnapshot
