import SailControl

/-! The mathematical AddWithCarry rule from v8_base.sail computes two
unbounded sums. RetailDecode uses a carry bit and a relation between
operand and result sign bits. The comparison holds for every positive
width and either carry input, including complemented operands. -/
namespace NiuePay.SailAddition
open RetailDecode (arithmetic cut mask nz)
open SailControl (trunc)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def signedValue (half x : Nat) : Int :=
  if half ≤ x then (x : Int) - 2*(half : Int) else x

def addWithCarry (width x y carry : Nat) : Nat × Nat :=
  let half := 2^(width-1)
  let u := x+y+carry
  let v := signedValue half x + signedValue half y + (carry : Int)
  let r := u % 2^width
  (r, (if half ≤ r then 8 else 0) + (if r = 0 then 4 else 0) +
    (if r = u then 0 else 2) + (if signedValue half r = v then 0 else 1))

theorem sign (v k : Nat) (h : v < 2^(k+1)) : v.testBit k = decide (2^k ≤ v) := by
  by_cases lt : v < 2^k
  · rw [Nat.testBit_lt_two_pow lt,decide_eq_false (Nat.not_le.mpr lt)]
  · have le := Nat.le_of_not_gt lt
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt le h,decide_eq_true le]

theorem overflow (h a b c r : Nat) (ha : a < h*2) (hb : b < h*2) (hc : c ≤ 1)
    (hr : r < h*2) (sum : a+b+c = r ∨ a+b+c = r+h*2) :
    (if (decide (h ≤ a) == decide (h ≤ b)) && (decide (h ≤ a) != decide (h ≤ r))
      then 1 else 0) =
    (if signedValue h r = signedValue h a + signedValue h b + (c : Int) then 0 else 1) := by
  by_cases x : h ≤ a <;> by_cases y : h ≤ b <;> by_cases z : h ≤ r <;>
    simp [x,y,z,signedValue] <;> omega

theorem arithmeticEq (k x y carry : Nat) (minus : Bool) (one : carry ≤ 1) :
    arithmetic (k+1) x y carry minus =
    addWithCarry (k+1) (x % 2^(k+1))
      (if minus then 2^(k+1)-1-y%2^(k+1) else y%2^(k+1)) carry := by
  let a := x % 2^(k+1)
  let b := if minus then 2^(k+1)-1-y%2^(k+1) else y%2^(k+1)
  let u := a+b+carry
  let r := u % 2^(k+1)
  have pos := Nat.two_pow_pos (k+1)
  have ha : a < 2^(k+1) := Nat.mod_lt _ pos
  have hb : b < 2^(k+1) := by
    unfold b
    split
    · omega
    exact Nat.mod_lt _ pos
  have hr : r < 2^(k+1) := Nat.mod_lt _ pos
  have hu : u < 2^(k+1+1) := by
    rw [Nat.pow_succ]
    unfold u
    omega
  have parts : u = r ∨ u = r+2^(k+1) := by
    by_cases small : u < 2^(k+1)
    · exact Or.inl (Nat.mod_eq_of_lt small).symm
    · have mod : r = u-2^(k+1) := by
        rw [show r = u % 2^(k+1) by rfl,Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
            Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hu; omega)]
      exact Or.inr (by omega)
  have high : (if u.testBit (k+1) then 2 else 0) = (if r = u then 0 else 2) := by
    rw [sign _ _ hu]
    simp only [decide_eq_true_eq]
    split <;> split <;> omega
  have ov := overflow (2^k) a b carry r (by rwa [← Nat.pow_succ]) (by rwa [← Nat.pow_succ])
    one (by rwa [← Nat.pow_succ]) (by rwa [← Nat.pow_succ])
  have m : mask (k+1) = 2^(k+1)-1 := by simp only [mask,Nat.one_shiftLeft]
  simp only [arithmetic,addWithCarry,nz,trunc,m,Nat.add_sub_cancel]
  change (r,(if r.testBit k then 8 else 0) + (if r = 0 then 4 else 0) +
    (if u.testBit (k+1) then 2 else 0) +
    (if (a.testBit k == b.testBit k) && (a.testBit k != r.testBit k) then 1 else 0)) = _
  rw [high,sign a k ha,sign b k hb,sign r k hr,ov]
  simp only [decide_eq_true_eq]
  rfl

#print axioms sign
#print axioms overflow
#print axioms arithmeticEq
end NiuePay.SailAddition
