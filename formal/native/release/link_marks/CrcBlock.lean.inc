theorem raw@0@ : ((project @0@ [@2@]).map (fun ops => (@1@,ops))) = body @0@ := by decide +kernel
theorem local@0@ : law @0@ @1@ ((body @0@).get!.2) := by
  intro n s h ok
  obtain ⟨d,r,t,f⟩ := s
  simp only [inv] at ok
  simp only [body,Option.get!_some, safe,admissible,advance,next,applyOp,List.length_cons,List.length_nil]
  try simp only [Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, not_false_eq_true] at *
  all_goals first | (simp [inv,limit] at *; omega) | (split <;> simp_all [inv,limit] <;> omega)
