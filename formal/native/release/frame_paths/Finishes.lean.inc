theorem finishes@0@ (picks : Nat → Nat → Bool) :
    Norito.Release.Bounds.runs (Norito.Release.Bounds.program env false imageTable) picks @1@ [@2@] = true :=
  entryFinishes @2@ @1@ (by decide +kernel) picks
