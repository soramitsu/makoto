import EffectRuntime

/-! A compositional range proof for the operands of machine conversions.
    The leaves use the type or producer ranges of their own occurrence.
    Different occurrences need not have equal values. -/
namespace NiuePay.EffectRanges
open EffectProgram
set_option autoImplicit false
set_option maxHeartbeats 8000000

inductive Op where
  | add | sub | mul | quo | rem | least | most | below | either | ascending | descending | magnitude

abbrev Bound := Int × Int

def product (a b : Bound) : Bound :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))

def combine (a b : Bound) : Op → Bound
  | .add => (a.1+b.1,a.2+b.2)
  | .sub => (a.1-b.2,a.2-b.1)
  | .mul => product a b
  | .quo => (a.1/b.2,a.2/b.1)
  | .rem => (0,b.2-1)
  | .least => (min a.1 b.1,min a.2 b.2)
  | .most => (max a.1 b.1,max a.2 b.2)
  | .below => (a.1,min a.2 (b.2-1))
  | .either => (min a.1 b.1,max a.2 b.2)
  | .ascending => (a.1,b.2)
  | .descending => (b.1,a.2)
  | .magnitude => (0,max (-a.1) a.2)

def allows (a b : Bound) : Op → Bool
  | .quo => decide (0 ≤ a.1 ∧ 0 < b.1)
  | .rem => decide (0 < b.1)
  | _ => true

def step (x y n : Int) : Op → Prop
  | .add => n = x+y
  | .sub => n = x-y
  | .mul => n = x*y
  | .quo => n = x/y
  | .rem => n = x%y
  | .least => n = min x y
  | .most => n = max x y
  | .below => n = x ∧ x < y
  | .either => n = x ∨ n = y
  | .ascending => n ∈ indices true x y
  | .descending => n ∈ indices false x y
  | .magnitude => n = ↑x.natAbs

def inside (a : Bound) (x : Int) := a.1 ≤ x ∧ x ≤ a.2

theorem times (a b : Bound) (x y : Int) (hx : inside a x) (hy : inside b y) :
    inside (product a b) (x*y) := by
  have row (z : Int) : min (z*b.1) (z*b.2) ≤ z*y ∧ z*y ≤ max (z*b.1) (z*b.2) := by
    by_cases h : 0 ≤ z
    · have := Int.mul_le_mul_of_nonneg_left hy.1 h
      have := Int.mul_le_mul_of_nonneg_left hy.2 h
      omega
    · have := Int.mul_le_mul_of_nonpos_left (by omega : z ≤ 0) hy.1
      have := Int.mul_le_mul_of_nonpos_left (by omega : z ≤ 0) hy.2
      omega
  have := row a.1
  have := row a.2
  simp only [inside,product]
  by_cases h : 0 ≤ y
  · have := Int.mul_le_mul_of_nonneg_right hx.1 h
    have := Int.mul_le_mul_of_nonneg_right hx.2 h
    omega
  · have := Int.mul_le_mul_of_nonpos_right hx.1 (by omega : y ≤ 0)
    have := Int.mul_le_mul_of_nonpos_right hx.2 (by omega : y ≤ 0)
    omega

theorem division (a b : Bound) (x y : Int) (hx : inside a x) (hy : inside b y)
    (ha : 0 ≤ a.1) (hb : 0 < b.1) : a.1/b.2 ≤ x/y ∧ x/y ≤ a.2/b.1 := by
  have py := Int.lt_of_lt_of_le hb hy.1
  have pb := Int.lt_of_lt_of_le py hy.2
  have na := Int.le_trans ha (Int.le_trans hx.1 hx.2)
  constructor
  · apply (Int.le_ediv_iff_mul_le py).mpr
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hy.2
       (Int.ediv_nonneg ha (Int.le_of_lt pb)))
       (Int.le_trans ((Int.le_ediv_iff_mul_le pb).mp (Int.le_refl _)) hx.1)
  · have above := Int.ediv_nonneg na (Int.le_of_lt hb)
    have h : x/y < a.2/b.1+1 := by
      apply (Int.ediv_lt_iff_lt_mul py).mpr
      exact Int.lt_of_le_of_lt hx.2 (Int.lt_of_lt_of_le
        ((Int.ediv_lt_iff_lt_mul hb).mp (by omega : a.2 / b.1 < a.2 / b.1 + 1))
        (Int.mul_le_mul_of_nonneg_left hy.1 (by omega)))
    omega

theorem advance (a b : Bound) (x y n : Int) (op : Op)
    (hx : inside a x) (hy : inside b y) (valid : allows a b op = true)
    (act : step x y n op) : inside (combine a b op) n := by
  cases op <;> simp only [step,allows,combine,decide_eq_true_eq] at valid act ⊢
  case mul => subst n; exact times a b x y hx hy
  case quo => subst n; exact division a b x y hx hy valid.1 valid.2
  case rem =>
    have := Int.lt_of_lt_of_le valid hy.1
    have := Int.emod_lt_of_pos x this
    have := Int.emod_nonneg x (by omega : y ≠ 0)
    simp only [inside] at *
    omega
  case ascending =>
    simp [indices] at act
    obtain ⟨i,hi,eq⟩ := act
    simp only [inside] at *
    omega
  case descending =>
    simp [indices] at act
    obtain ⟨i,hi,eq⟩ := act
    simp only [inside] at *
    omega
  all_goals simp only [inside] at *; omega

inductive Expr where
  | leaf (a : Bound)
  | node (op : Op) (l r : Expr)

def bounds : Expr → Bound
  | .leaf a => a
  | .node op l r => combine (bounds l) (bounds r) op

def valid : Expr → Bool
  | .leaf a => decide (a.1 ≤ a.2)
  | .node op l r => valid l && valid r && allows (bounds l) (bounds r) op

inductive Eval : Expr → Int → Prop where
  | leaf (a : Bound) (n : Int) (h : inside a n) : Eval (.leaf a) n
  | node {l r : Expr} {x y n : Int} {op : Op}
      (hl : Eval l x) (hr : Eval r y) (ok : step x y n op) : Eval (.node op l r) n

theorem sound {e : Expr} {n : Int} (h : Eval e n) (ok : valid e = true) :
    inside (bounds e) n := by
  induction h with
  | leaf _ _ bound => exact bound
  | node hl hr act ih jh =>
    simp only [valid,Bool.and_eq_true] at ok
    exact advance _ _ _ _ _ _ (ih ok.1.1) (jh ok.1.2) ok.2 act

def fits (e : Expr) := valid e && decide (-9223372036854775808 ≤ (bounds e).1 ∧
   (bounds e).2 < 9223372036854775808)

theorem exactCast {e : Expr} {n : Int} (h : Eval e n) (ok : fits e = true) :
    (BitVec.ofInt 64 n).toInt = n := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  have limits := sound h ok.1
  exact EffectRuntime.signed n (Int.le_trans ok.2.1 limits.1) (Int.lt_of_le_of_lt limits.2 ok.2.2)

theorem word (w n : Nat) (x : BitVec w) (small : w ≤ n) :
    inside (0,↑(2^n : Nat)-1) x.toNat ∧
    inside (-2^(n-1),2^(n-1)-1) x.toInt := by
  have unsigned := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) small)
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  have mono : (2:Int)^(w-1) ≤ 2^(n-1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right small 1)
  simp only [inside]
  omega

theorem shifts (x : Int) : x <<< 3 = x * 8 ∧ x >>> 4 = x / 16 := by
  rw [Int.shiftLeft_eq,Int.shiftRight_eq_div_pow]
  exact ⟨rfl,rfl⟩

theorem power (x : BitVec 4) : 1 ≤ 2^x.toNat ∧ (2:Nat)^x.toNat ≤ 32768 := by
  exact ⟨Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide)
    (show x.toNat ≤ 15 from Nat.le_of_lt_succ x.isLt)⟩

/-- Including every intermediate counter, not just a final result. -/
theorem counter (n : Nat) (x : Nat → Int) (lo hi a b : Int)
    (start : inside (lo,hi) (x 0))
    (steps : ∀ i < n, inside (a,b) (x (i+1) - x i)) :
    inside (lo + n*a,hi + n*b) (x n) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have prev := ih (fun i h => steps i (by omega))
    have next := steps n (by omega)
    simp only [inside,Int.natCast_succ,Int.add_mul,Int.one_mul] at *
    omega

#print axioms word
#print axioms shifts
#print axioms power
#print axioms counter
#print axioms times
#print axioms division
#print axioms advance
#print axioms sound
#print axioms exactCast
end NiuePay.EffectRanges
