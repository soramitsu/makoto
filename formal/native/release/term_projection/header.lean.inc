
abbrev Addr := BitVec 64
abbrev Mem := Addr → BitVec 8
abbrev Window := Addr × Addr

def fits (out cap : Addr) (r : Window) : Bool :=
  decide (out ≤ r.1) && decide (r.1 ≤ r.1+r.2) && decide (r.1+r.2 ≤ out+cap)

/-- A store or a contracted callee may place arbitrary bytes in its writable range. -/
inductive Effects : List Window → Mem → Mem → Prop where
  | done (a) : Effects [] a a
  | step (change : ∀ p, p < r.1 ∨ r.1+r.2 ≤ p → mid p = a p)
      (rest : Effects rs mid b) : Effects (r::rs) a b

theorem outside {rs a b out cap} (trace : Effects rs a b)
    (inside : rs.all (fits out cap) = true) (p : Addr)
    (away : p < out ∨ out+cap ≤ p) : b p = a p := by
  induction trace with
  | done => rfl
  | @step r mid a rs b change rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at inside
    have h := inside.1
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ih inside.2]; apply change; rcases away with hl | hr
    · exact Or.inl (Nat.lt_of_lt_of_le hl h.1.1)
    · exact Or.inr (Nat.le_trans h.2 hr)
