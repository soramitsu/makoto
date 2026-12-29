theorem raw@0@ : qualified @0@ ((code @0@).get!).1 ((code @0@).get!).2 @1@ ((CrcVector.body @0@).get!).2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro n s h ok; obtain ⟨d,r,t,f⟩ := s
  simp only [CrcVector.inv] at ok
  simp only [code,CrcVector.body,Option.get!_some,advance,next,applyOp,List.length_nil,List.length_cons]
  try simp only [Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, not_false_eq_true] at *
  all_goals first | (simp [credit,contiguous,limit] at *; omega) |
    (split <;> simp_all [credit,contiguous,limit] <;> omega)
