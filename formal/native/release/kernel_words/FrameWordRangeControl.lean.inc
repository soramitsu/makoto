theorem counterexample :
    (run 40 17 165 17 0).1 = true ∧ (run 40 17 165 17 0).2 = 17 ∧ (run 40 17 165 17 0).2 ≠ 165 := by decide
end ChangedFrameWordRange
#print axioms ChangedFrameWordRange.counterexample
