def Phase@0@ : Prop := Norito.Release.ClosedSHA.setup ((raw.extract @1@ @2@).toList) = true ∧
  (raw.extract @2@ @3@).toList = raw@4@ ∧ decoded@4@ = some (up @5@) ∧
  C@6@ ∧ ∀ z, Norito.Native.StreamBounds.Finishes (up @5@) 11 @7@.machine @8@ ⟨3,0,z⟩
theorem phase@0@ : Phase@0@ := ⟨by decide +kernel, by decide +kernel,lifted@4@,ok@6@,
  fun z => complete@4@ 0 z (by decide) (up @5@) lifted@4@⟩
theorem rejectsSeed@0@ : Norito.Release.ClosedSHA.setup (((raw.set! @1@ @9@).extract @1@ @2@).toList) = false := by decide +kernel
