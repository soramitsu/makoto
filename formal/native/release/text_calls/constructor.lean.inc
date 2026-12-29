theorem emptyCall (sp result : Nat) (stack : 65584 ≤ sp ∧ sp < limit)
    (dest : result+65544 < limit) (loans : Apart result 65544 (sp-65584) 65584) :
    emptyArgs @0@ @1@ @2@ @3@ @4@ sp result = some ⟨result,sp-65584+8,65535⟩ ∧
    CopyDomain ⟨result,sp-65584+8,65535⟩ result 65544 (sp-65584) 65584 :=
  ⟨rfl,constructorDomain sp result stack dest loans⟩
theorem changedConstructorCount : emptyArgs @0@ @1@ @2@ @3@ @5@ 70000 400000 ≠ some ⟨400000,4424,65535⟩ := by decide +kernel
