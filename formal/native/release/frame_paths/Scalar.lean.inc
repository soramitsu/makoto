def At@0@ (sp : BitVec 64) : Prop := ∀ picks, Norito.Release.Bounds.runs (Norito.Release.Bounds.program env false imageTable) picks @2@ [@3@] = true
theorem finishes@0@ (sp : BitVec 64) (room : @1@ < sp) : At@0@ sp := by
  unfold At@0@
  exact entryFinishes @3@ @2@ (by decide +kernel)
