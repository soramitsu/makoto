import ConcreteScalarEval

namespace NiuePay.ConcreteScalar

/- Branch order and terminal values are read from both saturation helpers.
   The zero-width case is included for ZeroUnsignedSatQ. -/
def clippingTree (low high x : Int) : Int × Bool :=
  if x > high then (high, true)
  else if x < low then (low, true)
  else (x, false)

theorem clipAgreement (low high x : Int) (ordered : low ≤ high) :
    clippingTree low high x = (min high (max low x), min high (max low x) != x) := by
  unfold clippingTree
  split
  · rw [Int.max_eq_right (by omega), Int.min_eq_left (by omega)]
    simp [show high ≠ x by omega]
  · split
    · rw [Int.max_eq_left (by omega), Int.min_eq_right ordered]
      simp [show low ≠ x by omega]
    · rw [Int.max_eq_right (by omega), Int.min_eq_right (by omega)]
      simp

def branchSat (a : Words) (signed report : Bool) (x : Value) (n w : Nat) : Value :=
  let low : Int := if signed then -(2^(n-1)) else 0
  let high : Int := (if signed then 2^(n-1) else 2^n) - 1
  let r := clippingTree low high x.v
  let value := bits a w r.1
  if report then pair value (boolean r.2) else value

theorem satAgreement (a : Words) (signed report : Bool) (x : Value) (n w : Nat) :
    branchSat a signed report x n w = saturation a signed report x n w := by
  unfold branchSat saturation
  have h : (if signed then -(2^(n-1)) else 0 : Int) ≤
      (if signed then 2^(n-1) else 2^n : Int) - 1 := by
    have ha : (0:Int) < 2^(n-1) := Int.pow_pos (by decide)
    have hb : (0:Int) < 2^n := Int.pow_pos (by decide)
    cases signed <;> simp <;> omega
  simp only [clipAgreement _ _ _ h]

theorem zeroWidth (x : Value) (w : Nat) :
    (saturation integers false true x 0 w).v = 0 := by
  have h : min (0:Int) (max 0 x.v) = 0 := Int.min_eq_left (by omega)
  simp [saturation, h, pair, bits, integers, residue]

/- AddWithCarry compares the result's unsigned reinterpretation with the
   mathematical sum. The executable model uses a threshold instead. -/
theorem carryComparison (w : Nat) (x : Int) (hx : 0 ≤ x) :
    (↑(integers.cast w x) : Int) ≠ x ↔ x ≥ 2^w := by
  have h : (0:Int) < 2^w := Int.pow_pos (by decide)
  simp only [integers, residue, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  constructor
  · intro hne
    by_cases hlt : x < 2^w
    · exact False.elim (hne (Int.emod_eq_of_lt hx hlt))
    · omega
  · intro hge
    have := Int.emod_lt_of_pos x h
    omega

theorem signComparison (w : Nat) (x : Int) :
    integers.signed w x < 0 ↔ 2 * integers.cast w x ≥ 2^w := by
  have hp : (0:Int) < ↑(2^w : Nat) := by simp only [Int.natCast_pow, Int.cast_ofNat_Int]; exact Int.pow_pos (by decide)
  have h := Int.emod_lt_of_pos x hp
  simp only [integers, decode, residue]
  split <;> omega

def addTree (x y c : Value) : Value :=
  let total := x.v + y.v + c.v
  let sum := bits vectors x.w total
  let overflow := vectors.signed x.w sum.v != vectors.signed x.w x.v + vectors.signed y.w y.v + c.v
  let n : Nat := if 2 * vectors.cast x.w sum.v ≥ 2^x.w then 8 else 0
  let z : Nat := if sum.v = 0 then 4 else 0
  let carry : Nat := if sum.v ≠ total then 2 else 0
  let code : Nat := n + z + carry + (if overflow then 1 else 0)
  pair sum (bits vectors 4 code)

theorem addAgreement (x y c : Value) (hx : 0 ≤ x.v) (hy : 0 ≤ y.v) (hc : 0 ≤ c.v) :
    addTree x y c = addCarry integers x y c := by
  have h := carryComparison x.w (x.v + y.v + c.v) (by omega)
  simp only [addTree, widthAgreement, addCarry, signComparison, bits, h]
  rfl

#print axioms satAgreement
#print axioms zeroWidth
#print axioms carryComparison
#print axioms signComparison
#print axioms addAgreement
end NiuePay.ConcreteScalar
