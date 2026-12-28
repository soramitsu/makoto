theorem counterexample :
    (run 40 165 23 0).1 = true ∧ (run 40 165 23 0).2 = 23 ∧ (run 40 165 23 0).2 ≠ 165 := by decide
end ChangedHeaderWordStore
#print axioms ChangedHeaderWordStore.counterexample
