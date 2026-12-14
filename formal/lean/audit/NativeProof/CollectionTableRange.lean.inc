-- One instance per specification access in the six four-bucket lemmas.
-- A whole chain fits its own length. All other accesses use the table
-- shape and the branch's original index or slice bounds.
theorem definedAtSite : @bounds@ := by
  intros
  first
  | exact ⟨Makoto.Seq.len_nonneg _, Int.le_refl _⟩
  | omega

run_cmd do
  checkNativeProofAxioms ``definedAtSite
