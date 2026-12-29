def selfWords : List Nat := [@0@]
def broken := down.set @1@ (.jump @1@)
theorem alteredDecode : lift @2@ @3@ @4@ selfWords = some broken := by decide +kernel
theorem noBound (n : Nat) (z : Bool) : ∀ fuel, ¬ExitWithin broken fuel ⟨@1@,n,z⟩ :=
  self_loop broken @1@ n z (by decide +kernel) (by decide +kernel)
