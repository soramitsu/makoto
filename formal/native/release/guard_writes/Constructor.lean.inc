def words_@0@ : List Nat := [@1@]
def writes_@0@ : List Window := [@2@]
theorem decoded_@0@ : body words_@0@ @3@ @4@ = some writes_@0@ := by decide +kernel
theorem safe_@0@ : writes_@0@.all (safe @3@ @5@ (@6@)) = true := by decide +kernel
theorem preserved_@0@ (top result : Int) (old new : Memory)
    (valid : result+@5@ ≤ top-@3@ ∨ top ≤ result) (actual : Trace top result @3@ writes_@0@ old new) :
    ∀ j : Int, 0 ≤ j → j < 8 → new (top+(@6@)+j) = old (top+(@6@)+j) :=
  intact (by decide +kernel) valid safe_@0@ actual
