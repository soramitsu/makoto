end TextAssign
run_cmd do
  for n in [``TextAssign.finishes, ``TextAssign.copyBranchMutation] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
#print axioms TextAssign.finishes
