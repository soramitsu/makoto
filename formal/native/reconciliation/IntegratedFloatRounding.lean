import Std

/-! Exact rounding for normalized magnitudes. The represented quantity
    has absolute value q + r/d, where q ≥ 0 and 0 ≤ r < d. -/
namespace NiuePay.IntegratedFloatRounding
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Direction where
  | nearestEven | positive | negative | zero | nearestAway
  deriving DecidableEq, Repr

/-- Round a floor and its nonnegative error as in FPToFixed. -/
def fromFloor (m : Direction) (q r d : Int) : Int :=
  let up := match m with
    | .nearestEven => decide (2*r > d ∨ (2*r = d ∧ q % 2 = 1))
    | .positive => decide (r ≠ 0)
    | .negative => false
    | .zero => decide (r ≠ 0 ∧ q < 0)
    | .nearestAway => decide (2*r > d ∨ (2*r = d ∧ q ≥ 0))
  if up then q+1 else q

/-- Round an absolute magnitude, then restore the sign. -/
def fromMagnitude (m : Direction) (neg : Bool) (q r d : Int) : Int :=
  let up := match m with
    | .nearestEven => decide (2*r > d ∨ (2*r = d ∧ q % 2 = 1))
    | .positive => decide (r ≠ 0 ∧ neg = false)
    | .negative => decide (r ≠ 0 ∧ neg = true)
    | .zero => false
    | .nearestAway => decide (2*r ≥ d)
  let z := if up then q+1 else q
  if neg then -z else z

theorem agreement (m : Direction) (neg : Bool) (q r d : Int)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : r < d) :
    fromMagnitude m neg q r d =
      if neg then
        if r = 0 then fromFloor m (-q) 0 d else fromFloor m (-q-1) (d-r) d
      else fromFloor m q r d := by
  cases m <;> cases neg <;> simp [fromFloor,fromMagnitude]
  all_goals grind

theorem negativeFloor (q r d : Int) (hr : 0 < r) (hd : r < d) :
    -(q*d+r) = (-q-1)*d+(d-r) ∧ 0 ≤ d-r ∧ d-r < d := by
  rw [Int.sub_mul,Int.neg_mul,Int.one_mul]
  omega

theorem towardZero (neg : Bool) (q r d : Int) :
    fromMagnitude .zero neg q r d = if neg then -q else q := by
  cases neg <;> rfl

/-- FPToFixedJS subtracts a multiple of 2^32 before taking the low bits.
    This result is independent of the choice of that multiple. -/
theorem jsLow (z k : Int) :
    BitVec.ofInt 32 (z - 2^32*k) = BitVec.ofInt 32 z := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ofInt,BitVec.toNat_ofInt]
  omega

theorem jsOutOfRange (q : Int) (negative : Bool) (h : 0 ≤ q) :
    let z := if negative then -q else q
    z < -(2^31) ∨ z > 2^31-1 ↔ q ≥ 2^31 + (if negative then 1 else 0) := by
  cases negative <;> simp <;> omega

#print axioms agreement
#print axioms negativeFloor
#print axioms towardZero
#print axioms jsLow
#print axioms jsOutOfRange
end NiuePay.IntegratedFloatRounding
