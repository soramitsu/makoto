import audit.NativeProof.Prelude
import audit.NativeProof.IntervalSource

namespace NativeProof.IntervalArithmetic

structure Interval where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq

def Contains (s : Interval) (x : Int) :=
  (∀ l ∈ s.lo, l ≤ x) ∧ (∀ u ∈ s.hi, x ≤ u)

def exact (x : Int) : Interval := ⟨some x, some x⟩
def unknown : Interval := ⟨none, none⟩

theorem exact_iff (n x : Int) : Contains (exact n) x ↔ x = n := by
  simp [exact, Contains]; omega

theorem unknown_contains (x : Int) : Contains unknown x := by simp [Contains, unknown]

/-- Checked host arithmetic may forget an unrepresentable endpoint. -/
def checked (x : Int) : Option Int := if -(2^127) ≤ x ∧ x < 2^127 then some x else none

theorem checked_value (n x : Int) (h : x ∈ checked n) : x = n := by
  unfold checked at h
  split at h <;> simp_all

def merge (op : Int → Int → Int) : Option Int → Option Int → Option Int
  | some a, some b => some (op a b)
  | a, none => a
  | none, b => b

def intersection (a b : Interval) : Interval := ⟨merge max a.lo b.lo, merge min a.hi b.hi⟩

theorem intersection_contains {a b : Interval} {x : Int} (ha : Contains a x) (hb : Contains b x) :
    Contains (intersection a b) x := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  constructor
  · cases al <;> cases bl <;> simp_all [Contains, intersection, merge] <;> omega
  · cases au <;> cases bu <;> simp_all [Contains, intersection, merge] <;> omega

def pair (op : Int → Int → Int) (l r : Option Int) : Option Int := do
  return op (← l) (← r)

def hull (a b : Interval) : Interval := ⟨pair min a.lo b.lo, pair max a.hi b.hi⟩

theorem hull_contains (a b : Interval) (x : Int) (h : Contains a x ∨ Contains b x) :
    Contains (hull a b) x := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  constructor
  · cases al <;> cases bl <;> simp_all [Contains, hull, pair] <;> omega
  · cases au <;> cases bu <;> simp_all [Contains, hull, pair] <;> omega

def neg (s : Interval) : Interval :=
  ⟨s.hi.bind (fun h => checked (-h)), s.lo.bind (fun l => checked (-l))⟩

theorem neg_contains (s : Interval) (x : Int) (h : Contains s x) : Contains (neg s) (-x) := by
  rcases s with ⟨l, u⟩
  constructor
  · intro n hn
    cases u with
    | none => simp [neg] at hn
    | some k =>
      have := h.2 k (by simp)
      have := checked_value (-k) n hn
      omega
  · intro n hn
    cases l with
    | none => simp [neg] at hn
    | some k =>
      have := h.1 k (by simp)
      have := checked_value (-k) n hn
      omega

def add (a b : Interval) : Interval :=
  ⟨(pair (· + ·) a.lo b.lo).bind checked, (pair (· + ·) a.hi b.hi).bind checked⟩

theorem add_contains {a b : Interval} {x y : Int} (ha : Contains a x) (hb : Contains b y) :
    Contains (add a b) (x+y) := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  constructor
  · intro n hn
    cases al <;> cases bl <;> simp [add, pair] at hn
    rename_i l r
    have := checked_value _ _ hn
    have := ha.1 l (by simp)
    have := hb.1 r (by simp)
    omega
  · intro n hn
    cases au <;> cases bu <;> simp [add, pair] at hn
    rename_i l r
    have := checked_value _ _ hn
    have := ha.2 l (by simp)
    have := hb.2 r (by simp)
    omega


theorem product_corners (al ah bl bh x y : Int)
    (xl : al ≤ x) (xh : x ≤ ah) (yl : bl ≤ y) (yh : y ≤ bh) :
    fourLo (al*bl) (al*bh) (ah*bl) (ah*bh) ≤ x*y ∧
    x*y ≤ fourHi (al*bl) (al*bh) (ah*bl) (ah*bh) := by
  unfold fourLo fourHi
  by_cases sign : 0 ≤ y
  · have below := Int.mul_le_mul_of_nonneg_right xl sign
    have above := Int.mul_le_mul_of_nonneg_right xh sign
    constructor
    · by_cases pos : 0 ≤ al
      · have := Int.mul_le_mul_of_nonneg_left yl pos; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : al ≤ 0) yh; omega
    · by_cases pos : 0 ≤ ah
      · have := Int.mul_le_mul_of_nonneg_left yh pos; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : ah ≤ 0) yl; omega
  · have below := Int.mul_le_mul_of_nonpos_right xh (by omega : y ≤ 0)
    have above := Int.mul_le_mul_of_nonpos_right xl (by omega : y ≤ 0)
    constructor
    · by_cases pos : 0 ≤ ah
      · have := Int.mul_le_mul_of_nonneg_left yl pos; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : ah ≤ 0) yh; omega
    · by_cases pos : 0 ≤ al
      · have := Int.mul_le_mul_of_nonneg_left yh pos; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : al ≤ 0) yl; omega

def lowerProduct (a b : Interval) : Interval :=
  match a.lo, b.lo with
  | some l, some r =>
    if 0 ≤ l ∧ 0 ≤ r then ⟨some ((checked (l*r)).getD 0), none⟩ else unknown
  | _, _ => unknown

theorem lowerProduct_contains (a b : Interval) (x y : Int) (ha : Contains a x) (hb : Contains b y) :
    Contains (lowerProduct a b) (x*y) := by
  unfold lowerProduct
  split
  next l r hl hr =>
    split
    next nonnegative =>
      have xl := ha.1 l hl
      have yl := hb.1 r hr
      have bound : l*r ≤ x*y :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right xl nonnegative.2)
          (Int.mul_le_mul_of_nonneg_left yl (by omega))
      have prod0 : 0 ≤ x*y := Int.mul_nonneg (by omega) (by omega)
      cases ok : checked (l*r) with
      | none => simp [Contains, prod0]
      | some n =>
        have h := checked_value _ n ok
        simp [Contains, h, bound]
    · exact unknown_contains _
  · exact unknown_contains _

def fourCorners (a b : Interval) : Option Interval := do
  let al ← a.lo
  let ah ← a.hi
  let bl ← b.lo
  let bh ← b.hi
  let p ← checked (corner0 al ah bl bh)
  let q ← checked (corner1 al ah bl bh)
  let r ← checked (corner2 al ah bl bh)
  let s ← checked (corner3 al ah bl bh)
  return ⟨some (fourLo p q r s), some (fourHi p q r s)⟩

theorem fourCorners_contains (a b result : Interval) (x y : Int) (ha : Contains a x)
    (hb : Contains b y) (ok : fourCorners a b = some result) : Contains result (x*y) := by
  cases al : a.lo <;> cases ah : a.hi <;> cases bl : b.lo <;> cases bh : b.hi <;>
    simp [fourCorners, corner0, corner1, corner2, corner3, al, ah, bl, bh] at ok
  rename_i al' ah' bl' bh'
  have corner := product_corners al' ah' bl' bh' x y (ha.1 _ al) (ha.2 _ ah) (hb.1 _ bl) (hb.2 _ bh)
  cases p : checked (al'*bl') <;> simp [p] at ok
  cases q : checked (al'*bh') <;> simp [q] at ok
  cases r : checked (ah'*bl') <;> simp [r] at ok
  cases s : checked (ah'*bh') <;> simp [s] at ok
  subst result
  simpa [Contains, checked_value _ _ p, checked_value _ _ q, checked_value _ _ r, checked_value _ _ s] using corner

def product (a b : Interval) :=
  if a = exact 0 ∨ b = exact 0 then exact 0 else (fourCorners a b).getD (lowerProduct a b)

theorem product_contains (a b : Interval) (x y : Int) (ha : Contains a x) (hb : Contains b y) :
    Contains (product a b) (x*y) := by
  unfold product
  split
  next zero =>
    rw [exact_iff]
    rcases zero with rfl | rfl
    · simp [(exact_iff _ _).mp ha]
    · simp [(exact_iff _ _).mp hb]
  next =>
    cases candidate : fourCorners a b with
    | none => exact lowerProduct_contains _ _ _ _ ha hb
    | some out => exact fourCorners_contains _ _ _ _ _ ha hb candidate

theorem mod_bounds (x y hi : Int) (positive : 0 < y) (bound : y ≤ hi) :
    0 ≤ x % y ∧ x % y ≤ hi - 1 := by
  have := Int.emod_lt_of_pos x positive
  exact ⟨Int.emod_nonneg _ (by omega), by omega⟩

theorem div_bounds (x y high low : Int) (x0 : 0 ≤ x) (xhi : x ≤ high) (y0 : 0 < low)
    (ylo : low ≤ y) : 0 ≤ x / y ∧ x / y ≤ high / low := by
  have ypos : 0 < y := by omega
  have nonneg := Int.ediv_nonneg x0 (Int.le_of_lt ypos)
  have small := Int.mul_le_mul_of_nonneg_left ylo nonneg
  have prod : (x/y)*y ≤ x := (Int.le_ediv_iff_mul_le ypos).mp (Int.le_refl _)
  exact ⟨nonneg, (Int.le_ediv_iff_mul_le y0).mpr (by omega)⟩


def orderHolds (op : Order) (x y : Int) : Prop :=
  match op with | .le => x ≤ y | .lt => x < y | .ge => y ≤ x | .gt => y < x

def acceptsOrder (op : Order) (x y : Interval) : Bool := Id.run do
  let (swap, strict) := direction op
  let (first, second) := if swap then (y, x) else (x, y)
  let some a := first.hi | return false
  let some b := second.lo | return false
  return if strict then decide (a < b) else decide (a ≤ b)

theorem order_sound (op : Order) (a b : Interval) (x y : Int)
    (ha : Contains a x) (hb : Contains b y) (ok : acceptsOrder op a b = true) :
    orderHolds op x y := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  cases op <;> cases al <;> cases au <;> cases bl <;> cases bu <;>
    simp_all [Contains, acceptsOrder, direction, orderHolds] <;> omega


end NativeProof.IntervalArithmetic
