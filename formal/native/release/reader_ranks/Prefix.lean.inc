def prefixPaths (w : Witness) : Paths :=
  let a0len := w.size
  let a1 := w.first
  let a2 := w.last
  let a3 := w.mode
  let initialBytes := w.bytes
@0@  @1@
theorem prefixFinishes (w : Witness) (h : canonical w.mode = true) :
    ∃ steps, (prefixPaths w).has steps ∧ steps ≤ 142 := by
  have kernel := entryFinishes @2@
  change (!canonical w.mode || (prefixPaths w).within 142) = true at kernel
  rw [h] at kernel
  exact Paths.select _ _ kernel
