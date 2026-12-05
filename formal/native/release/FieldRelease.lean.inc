-- Prefix bytes occupy precisely the width discharged by the concrete store
-- trace. The remaining output equals the old child at its new location and
-- retains the original value at every other address.
def fieldPrefix (m bytes : Nat → UInt8) (p w i : Nat) : UInt8 :=
  if p ≤ i ∧ i < p+w then bytes (i-p) else m i

theorem release_field_contents (m bytes : Nat → UInt8) (p r e n : Nat) :
    fieldPrefix (if e=0 then m else backwards m (p+r) (p+r+e) n) bytes p (r+e) =
    fun i => if p ≤ i ∧ i < p+(r+e) then bytes (i-p)
      else if p+r+e ≤ i ∧ i < p+r+e+n then m (p+r+(i-(p+r+e))) else m i := by
  have h : (if e=0 then m else backwards m (p+r) (p+r+e) n) =
      move m (p+r) (p+r+e) n := by
    split
    · rename_i he
      subst e
      funext i
      simp only [move, Nat.add_zero]
      split <;> first | rfl | (congr 1 <;> omega)
    · exact backwards_is_memmove m (p+r) (p+r+e) n (by omega)
  rw [h]
  rfl

theorem release_field_value_domain (p r child lim : Int)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (h : p+r ≤ child ∧ child ≤ lim ∧ lim < 2^64) :
    0 ≤ child-(p+r) ∧ child-(p+r) < 2^64 := by omega
