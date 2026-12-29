theorem fixture@0@Returns@1@ (args : List Nat → Nat → UtfArgs) (pick : List Nat → Nat → Bool) :
    ∃ n, Returns realProgram (normalPick pick (fun atPC =>
      if atPC = @2@ then reloadResult slide @3@ @4@ @5@ t else true))
      (callee args) [] @0@ n ∧ n ≤ @6@ := by
  apply joined _ _ _ _ (by decide +kernel)
  intro atPC _
  split
  · exact normal@2@ top slide s t fits beforeFP afterFP stable trace
  · rfl
