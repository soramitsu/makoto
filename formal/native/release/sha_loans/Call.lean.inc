theorem straight@0@ : depth (@0@-8) = depth @0@ ∧ depth (@0@-4) = depth @0@ ∧
    fp (@0@-8) = fp @0@ ∧ fp (@0@-4) = fp @0@ := by decide +kernel
theorem decode@0@ : args @0@ @1@ = some (@2@,@3@) := by decide +kernel
theorem within@0@ : valid (depth @0@) (@2@) (@3@) @4@ @5@ := by
  unfold valid; decide +kernel
theorem composed@0@ (top x29 : Int) (d : Nat) (r : Reach env f ⟨@0@,d⟩ x29)
    (stack : 0 ≤ top - d ∧ top < 2^64) (align : top % 16 = 0) :
    ∃ s b, arguments @0@ (atPC (@0@-8)) (atPC (@0@-4)) (atPC @0@) d @1@ (some x29) = some (s,b) ∧
      0 ≤ top+s ∧ top+s+@4@ ≤ top ∧ 0 ≤ top+b ∧ top+b+@5@ ≤ top ∧
      top+s+@4@ < 2^64 ∧ top+b+@5@ < 2^64 ∧
      (top+s+@4@ ≤ top+b ∨ top+b+@5@ ≤ top+s) ∧ (top+s) % 8 = 0 := by
  have hd := depth_invariant frameInvariant r
  have hf : x29 = (@6@ : Int) := fp_invariant frameInvariant initialFrame allEdges r _ (by change fp @0@ = some (@6@ : Int); decide +kernel)
  rw [← hd] at stack ⊢
  rw [hf]
  exact ⟨_, _, decode@0@, loans within@0@ stack align⟩
