theorem field_regions (p c l r e : Int) :
    l < c ∨ (c ≤ l ∧ c < p) ∨ (c ≤ l ∧ p ≤ c ∧ c < p+r) ∨
    (c ≤ l ∧ p+r ≤ c ∧ l < c+e) ∨ (p+r ≤ c ∧ c+e ≤ l) := by omega
