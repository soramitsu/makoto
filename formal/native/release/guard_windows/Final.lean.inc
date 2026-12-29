def windows_@0@ : List Window := [@1@]
theorem safe_@0@ : windows_@0@.all (safe @2@ @3@ (@4@)) = true := by decide +kernel
theorem protected_@0@ (top result : Int) (before after : Memory)
    (disjoint : result+@3@ ≤ top-@2@ ∨ top ≤ result)
    (writes : Trace top result @2@ windows_@0@ before after) :
    ∀ j : Int, 0 ≤ j → j < 8 → after (top+(@4@)+j) = before (top+(@4@)+j) :=
  intact (by decide +kernel) disjoint safe_@0@ writes
