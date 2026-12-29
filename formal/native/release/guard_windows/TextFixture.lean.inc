def permitted_fixture : List Window := [@0@]
theorem safe_fixture : permitted_fixture.all (safe @1@ 0 (@2@)) = true := by decide +kernel
theorem protected_fixture (top : Int) (before after : Norito.Release.FinalGuard.Memory)
    (effects : Trace top top @1@ permitted_fixture before after) :
    ∀ j : Int, 0 ≤ j → j<8 → after (top+(@2@)+j)=before (top+(@2@)+j) :=
  intact (by decide +kernel) (Or.inr (by omega)) safe_fixture effects
theorem changedSuffixHits : (suffixStore @3@ @1@ @4@ @5@).map (safe @1@ 0 (@2@)) = some false := by decide +kernel
