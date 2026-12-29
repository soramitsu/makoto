def permitted_publicText : List Window := [@0@]
theorem safe_publicText : permitted_publicText.all (safe @1@ 65544 (@2@)) = true := by decide +kernel
theorem protected_publicText (top result : Int) (before after : Norito.Release.FinalGuard.Memory)
    (valid : result+65544 ≤ top-@1@ ∨ top ≤ result) (effects : Trace top result @1@ permitted_publicText before after) :
    ∀ j : Int, 0 ≤ j → j<8 → after (top+(@2@)+j)=before (top+(@2@)+j) :=
  intact (by decide +kernel) valid safe_publicText effects
