def returnedHeader (w fpBelowSP : Nat) : Option Range :=
  if w &&& 0xffc003ff = 0xd10003a8 then some ⟨fpBelowSP + ((w >>> 10)%4096),32⟩ else none
theorem genuineOverlap : (returnedHeader @1@ @2@).map (misses @3@) = some false := by decide +kernel
theorem originalSeparated : (returnedHeader @0@ @2@).map (misses @3@) = some true := by decide +kernel
