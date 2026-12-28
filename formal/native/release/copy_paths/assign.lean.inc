import TextObjectCandidate
open Makoto.NativeLoops.Suffix Norito.Native.TextObject
theorem assignmentSlot (m : Memory) (s d n top i : Nat) (valid : Bool)
    (loan : d+65544 ≤ top-8 ∨ top ≤ d) (lo : top-8 ≤ i) (hi : i < top) :
    (nativeAssign @0@ @1@ m s d n valid).2 i = m i := by
  unfold nativeAssign
  split
  · rfl
  · rename_i small
    split
    · rfl
    · dsimp only
      unfold storeLen move
      split
      · rename_i field; omega
      · split
        · rename_i copied
          have limit : n < 65536 := by
            change ¬ n / 65536 ≠ 0 at small
            omega
          omega
        · rfl
theorem sourceSlot (m : Memory) (s d n top i : Nat) (valid : Bool)
    (sep : s+n ≤ d ∨ d+n ≤ s) (loan : d+65544 ≤ top-8 ∨ top ≤ d)
    (lo : top-8 ≤ i) (hi : i < top) : (sourceAssign m s d n valid).2 i = m i := by
  rw [← assigned _ _ _ _ _ sep]
  exact assignmentSlot _ _ _ _ _ _ _ loan lo hi
#print axioms assignmentSlot
#print axioms sourceSlot
