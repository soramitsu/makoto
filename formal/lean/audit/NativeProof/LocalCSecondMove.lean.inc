import LocalCSecondStep

/-!
The value may have moved to slot zero. Preserve its bytes by the
current pair's disjointness, including when its address precedes the
key or either range crosses a previous slot boundary.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Same used block event count)
open LocalCCleanup (movedWord)
open LocalCReuse (Plan Place)

variable {m u : Memory} {v : Visible} {key val : List Byte} {base a b : Nat}

theorem nextSlot (env : Start v m base a b key val) (step : Step v m u base (count key val) 0 a key)
    (value : val ≠ []) : Slot v u 0 (base+used 0 key) b val.length := by
  have old := env.second value
  by_cases empty : key = []
  · rw [step.skip empty]
    simpa only [used,if_pos empty] using old
  have copy := step.copy empty
  have first : used 0 key = 1 := by rw [used,if_neg empty]
  have total : count key val = 2 := by rw [count,first,used,if_neg value]
  rw [total] at copy
  rw [first] at old ⊢
  have moved (off : Nat) (lim : off+8 ≤ 36) (j : Nat) (hj : j < 8) :
      u (block 0+off+j) = m (block 1+off+j) := by
    rw [Nat.add_assoc,Nat.add_assoc]
    exact copy (off+j) (by omega)
  have live : Same m u b val.length := by
    intro j hj
    have apart := env.plan.apart
    have range := env.plan.valAt.range value
    apply step.frame
    rw [total]
    unfold Outside event
    omega
  have s := step.state.s
  exact ⟨movedWord old.ptr (s.pub (by decide)) (moved 0 (by decide)),
    movedWord old.size (s.pub (by decide)) (moved 8 (by decide)),
    movedWord old.id (s.pub (by decide)) (moved 16 (by decide)),old.range,live.live old.bytes⟩

theorem secondVector (env : Start v m base a b key val) (step : Step v m u base (count key val) 0 a key) :
    Vector v u 4120 b val := by
  have range := env.plan.keyAt.range
  by_cases nil : key = []
  · rw [step.skip nil];exact env.right
  have lo := range nil
  apply env.right.after
  intro j hj
  apply step.frame
  unfold Outside event
  omega


theorem keptKey (last : Step v m u base (count key val) (used 0 key) b val)
    (plan : Plan a b key val) (nonempty : key ≠ []) (gone : Gone m base (count key val) 0 a key.length) :
    Gone u base (count key val) 0 a key.length := by
  by_cases nil : val = []
  · rw [last.skip nil];exact gone
  have one : used 0 key = 1 := by rw [used,if_neg nonempty]
  rw [one] at last
  have bound := last.state.bound
  have lo := plan.keyAt.range nonempty
  have hi := plan.valAt.range nil
  have apart := plan.apart
  refine ⟨gone.1.keep ?_ ?_,?_⟩
  · intro j hj
    apply last.frame
    unfold Outside event
    omega
  · intro j hj
    apply last.frame
    unfold Outside event
    omega
  · intro j hj
    rw [last.frame _ (by unfold Outside event;omega)]
    exact gone.2 j hj

run_cmd do
  checkNativeProofAxioms ``nextSlot
  checkNativeProofAxioms ``secondVector
  checkNativeProofAxioms ``keptKey

end NativeProof.LocalCSecond
