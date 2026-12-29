example (sp : Nat) (stack : @0@ < sp ∧ sp < 2^64 ∧ sp%16=0) :
    wellPlaced sp @0@ @1@ @2@ @3@ := by unfold wellPlaced; omega
