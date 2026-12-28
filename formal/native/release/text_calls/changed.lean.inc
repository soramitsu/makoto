theorem wrongAliasBranch : decodeDispatch @0@ @1@ @2@ @3@ @4@ = none := by decide +kernel
theorem wrongCount : setup @5@ (fun i => i) ≠ some ⟨19,1,20⟩ := by decide +kernel
