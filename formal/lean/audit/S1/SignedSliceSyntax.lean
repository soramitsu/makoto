import SignedScaleSyntax

/-! A mutable slice selected by a signed affine expression. Start, both
factors and width are runtime i64 arguments. All four domains can cross
zero. The product is checked before either sum or either conversion. -/
namespace Makoto.S1.SignedSlice
open SignedScale (Word)

structure Bounds where
  lo : Int
  hi : Int

def Bounds.Has (b : Bounds) (i : Int) := Word i ∧ b.lo ≤ i ∧ i ≤ b.hi
def Bounds.Ordered (b : Bounds) := Word b.lo ∧ Word b.hi ∧ b.lo ≤ b.hi

structure Shape where
  n : Nat
  value : Nat
  expect : Nat
  start : Bounds
  step : Bounds
  delta : Bounds
  width : Bounds

def Shape.Bounded (q : Shape) :=
  q.n ≤ 65535 ∧ q.value < 256 ∧ q.expect < 256 ∧ q.start.Ordered ∧ q.step.Ordered ∧
  q.delta.Ordered ∧ q.width.Ordered

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded Bounds.Ordered; infer_instance

def Shape.Input (q : Shape) (x i j d : Int) :=
  q.start.Has x ∧ q.step.Has i ∧ q.delta.Has j ∧ q.width.Has d

def Fits (n : Nat) (x i j d : Int) :=
  Word (i*j) ∧ Word (x+i*j) ∧ Word (x+i*j+d) ∧
  0 ≤ x+i*j ∧ x+i*j < x+i*j+d ∧ x+i*j+d ≤ n

def Shape.Safe (q : Shape) :=
  q.value = q.expect ∧ ∀ x i j d, q.Input x i j d → Fits q.n x i j d

-- Extrema of the bilinear term over the closed rectangle suffice.
def Shape.Corners (q : Shape) :=
  let a := q.step.lo * q.delta.lo
  let b := q.step.lo * q.delta.hi
  let c := q.step.hi * q.delta.lo
  let d := q.step.hi * q.delta.hi
  let l := min (min a b) (min c d)
  let h := max (max a b) (max c d)
  q.value = q.expect ∧ Word l ∧ Word h ∧ 0 ≤ q.start.lo + l ∧
    0 < q.width.lo ∧ q.start.hi + h + q.width.hi ≤ q.n

instance (q : Shape) : Decidable q.Corners := by unfold Shape.Corners; dsimp; infer_instance

theorem span {a b v : Int} (l : a ≤ v) (h : v ≤ b) (m : Int) :
    min (m*a) (m*b) ≤ m*v ∧ m*v ≤ max (m*a) (m*b) := by
  by_cases pos : 0 ≤ m
  · have := Int.mul_le_mul_of_nonneg_left l pos
    have := Int.mul_le_mul_of_nonneg_left h pos
    omega
  have neg : 0 ≤ -m := by omega
  have lo := Int.mul_le_mul_of_nonneg_left l neg
  have hi := Int.mul_le_mul_of_nonneg_left h neg
  simp only [Int.neg_mul] at lo hi
  omega

theorem Shape.corners_safe {q : Shape} (bound : q.Bounded) (ok : q.Corners) : q.Safe := by
  obtain ⟨same,lo,hi,first,pos,last⟩ := ok
  refine ⟨same,?_⟩
  rintro x i j d ⟨⟨_,x1,x2⟩,⟨_,i1,i2⟩,⟨_,j1,j2⟩,_,d1,d2⟩
  have a := span j1 j2 q.step.lo
  have b := span j1 j2 q.step.hi
  have c := span i1 i2 j
  rw [Int.mul_comm j q.step.lo,Int.mul_comm j q.step.hi,Int.mul_comm j i] at c
  have tiny := bound.1
  unfold Fits Word at *
  omega

end Makoto.S1.SignedSlice
