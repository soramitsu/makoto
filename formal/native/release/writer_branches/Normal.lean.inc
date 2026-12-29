theorem linkedCookie@0@ : @1@ = @2@ := by decide +kernel
theorem reversedCheck@0@ : decodeAll @3@ @4@ = none := by decide +kernel
theorem normal@0@@5@ :
    reloadResult slide @3@ @6@ @1@ t = true := by
  obtain ⟨code,dec,ok,_⟩ := @7@ top slide s t fits beforeFP afterFP stable trace
  simp [reloadResult,dec,ok]
