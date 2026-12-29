import HeaderWordStore
namespace HeaderWordStore
theorem fittedBoundary : (run 40 0x1020304050607080 23 37).2 = 128
    ∧ (run 40 0x1020304050607080 30 37).2 = 16
    ∧ (run 40 0x1020304050607080 22 37).2 = 37
    ∧ (run 40 0x1020304050607080 31 37).2 = 37 := by decide
end HeaderWordStore
