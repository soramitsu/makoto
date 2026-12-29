
theorem contextGuard@0@ (top ctx : Int) (privateFrame : ctx+@1@ ≤ top-@2@ ∨ top ≤ ctx) :
    ∃ off size slot, atPC @3@ = 0xaa0003f3 ∧ contextRange (atPC @0@) = some (off,size) ∧
      spill (atPC @4@) (atPC @5@) (@6@) = some slot ∧
      ∀ before after, StoreWrites before after (ctx+off) size → SameGuard before after (top+slot) := by
  refine ⟨@7@,@8@,@9@,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact context_preserves (by decide +kernel) (by decide +kernel) privateFrame
