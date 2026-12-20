import LocalCCleanupStep

/-!
After a nonempty key, --live selects the value block if it exists.
The second find therefore needs the contents of the new first slot.
Its pointer is the original address of the value allocation. It does
not depend on the key's contents or on the address of the slot.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte window)
open LocalCPrepare (Same used heap block event count)
open LocalCMove (Public Readable)
open LocalCTest (word)
open LocalCBucketEnd (initializedWord)

variable {m u : Memory} {v : Visible} {key val : List Byte}
  {fromAddr toAddr x total i : Nat}

theorem movedWord (src : word v m fromAddr 8 = some x) (pub : Public v toAddr 8)
    (copied : ∀ j, j < 8 → u (toAddr+j) = m (fromAddr+j)) :
    word v u toAddr 8 = some x := by
  obtain ⟨live,got⟩ := initializedWord src
  have readable : Readable u toAddr 8 := by
    intro j hj
    rw [copied _ hj]
    exact live j hj
  have same : window u ⟨toAddr,8⟩ = window m ⟨fromAddr,8⟩ := by
    unfold window
    apply List.map_congr_left
    intro j hj
    exact copied j (List.mem_range.mp hj)
  rw [LocalCAggregate.publicWord pub readable]
  unfold LocalCImages.scalar at got ⊢
  rw [same,got]

theorem nextSlot (env : Start v m key val) (step : Step v m u (count key val) 0 key)
    (value : val ≠ []) : Slot v u 0 (used 0 key) val.length := by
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
  have live : Same m u (heap 1) val.length := by
    intro j hj
    have keySize := env.left.bound
    have size := env.right.bound
    apply step.frame
    rw [total]
    unfold Outside event heap
    omega
  have s := step.state.s
  exact ⟨movedWord old.ptr (s.pub (by decide)) (moved 0 (by decide)),
    movedWord old.size (s.pub (by decide)) (moved 8 (by decide)),
    movedWord old.id (s.pub (by decide)) (moved 16 (by decide)),live.live old.bytes⟩

theorem secondVector (env : Start v m key val) (step : Step v m u (count key val) 0 key) :
    Vector v u 4120 (used 0 key) val := by
  apply env.right.after
  intro j hj
  apply step.frame
  unfold Outside event heap
  omega

theorem keptKey (value : Step v m u (count key val) (used 0 key) val)
    (size : key.length ≤ 8) (nonempty : key ≠ []) (gone : Gone m (count key val) 0 key.length) :
    Gone u (count key val) 0 key.length := by
  have one : used 0 key = 1 := by rw [used,if_neg nonempty]
  rw [one] at value
  have limit := value.state.bound
  refine ⟨gone.1.keep ?_ ?_,?_⟩
  · intro j hj
    apply value.frame
    unfold Outside event heap
    omega
  · intro j hj
    apply value.frame
    unfold Outside event heap
    omega
  · intro j hj
    rw [value.frame _ (by unfold Outside event heap;omega)]
    exact gone.2 j hj

run_cmd do
  checkNativeProofAxioms ``movedWord
  checkNativeProofAxioms ``nextSlot
  checkNativeProofAxioms ``secondVector
  checkNativeProofAxioms ``keptKey

end NativeProof.LocalCCleanup
