
/-- A concrete trace can visit any finite sequence of the recorded store windows. -/
inductive Uses (allowed : List Window) : Mem → Mem → Prop where
  | done (a) : Uses allowed a a
  | step (member : r ∈ allowed)
      (change : ∀ p, p < r.1 ∨ r.1+r.2 ≤ p → mid p = a p)
      (tail : Uses allowed mid b) : Uses allowed a b

theorem outsideAny {allowed a b out cap} (trace : Uses allowed a b)
    (ok : allowed.all (fits out cap) = true) (p : Addr)
    (away : p < out ∨ out+cap ≤ p) : b p = a p := by
  induction trace with
  | done => rfl
  | @step r mid a b member change tail ih =>
    have span := List.all_eq_true.mp ok r member
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at span
    rw [ih]; apply change
    rcases away with l|r
    · exact Or.inl (Nat.lt_of_lt_of_le l span.1.1)
    · exact Or.inr (Nat.le_trans span.2 r)
