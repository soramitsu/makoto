theorem originalResult : resultX8 @0@ @2@ = some (@3@) := by decide +kernel
theorem overlappingResult : resultX8 @1@ @2@ = some (@4@) ∧
    (-@2@ : Int) ≤ @4@ ∧ (@4@ : Int) ≤ @5@ ∧
    (@5@ : Int)+8 = @4@ + 28 ∧ (@5@ : Int)+8 ≤ 0 := by decide +kernel
