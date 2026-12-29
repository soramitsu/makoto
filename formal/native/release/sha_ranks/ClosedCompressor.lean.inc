def C@0@ : Prop := Frame.code = raw ∧ @1@.machineWords = [@2@] ∧ (∀ input oracle, Norito.Native.FixedRounds.returns @1@.machine oracle @3@ 0 input = true) ∧ CompressorLoan Frame.env Frame.f Frame.atPC @0@ @4@ @5@
theorem ok@0@ : C@0@ := ⟨rfl,by decide +kernel,@1@.allInputs,Frame.composed@0@⟩
