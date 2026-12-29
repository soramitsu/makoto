theorem mutated_destination : effect @0@ @1@ @2@ = some [⟨.stack,@3@,16⟩] := by decide +kernel
theorem mutated_overlaps : ((body [@4@] @1@ @2@).map (fun ws => ws.all (safe @1@ @5@ (@6@)))) = some false := by decide +kernel
