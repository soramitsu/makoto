
theorem guarded@0@ (top x29 : Int) (d : Nat) (r : Reach env f ⟨@0@,d⟩ x29) :
    ∃ state block slot, arguments @0@ (atPC (@0@-8)) (atPC (@0@-4)) (atPC @0@) d @1@ (some x29)
        = some (state,block) ∧
      spill (atPC @2@) (atPC @3@) x29 = some slot ∧
      valid d state block @4@ @5@ ∧
      (0 ≤ top-d ∧ top < 2^64 → 0 ≤ top+slot ∧ top+slot+8 ≤ 2^64) ∧
      ∀ before after, CompressorWrites before after (top-d) (top+state) @4@ →
        SameGuard before after (top+slot) := by
  have hd := depth_invariant frameInvariant r
  have hf : x29 = (@6@ : Int) := fp_invariant frameInvariant initialFrame allEdges r _
    (by change fp @0@ = some (@6@ : Int); decide +kernel)
  rw [← hd, hf]
  refine ⟨@7@,@8@,@9@,decode@0@,?_,within@0@,?_,?_⟩
  · decide +kernel
  · exact frame_address (by decide +kernel)
  · exact loan_preserves (by decide +kernel) (by decide +kernel) top
