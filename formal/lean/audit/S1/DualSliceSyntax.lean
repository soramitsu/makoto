import SignedSliceSyntax

/-! Independent signed endpoints. The inputs to one product and sum
are disjoint from those of the other. Neither calculation can assume
that its mathematical result is already representable. -/
namespace Makoto.S1.DualSlice
open SignedScale (Word)
open SignedSlice (Bounds)

structure Shape where
  n : Nat
  value : Nat
  expect : Nat
  start : Bounds
  step : Bounds
  delta : Bounds
  finish : Bounds
  stride : Bounds
  shift : Bounds

def Shape.Bounded (q : Shape) :=
  q.n ≤ 65535 ∧ q.value < 256 ∧ q.expect < 256 ∧ q.start.Ordered ∧ q.step.Ordered ∧
  q.delta.Ordered ∧ q.finish.Ordered ∧ q.stride.Ordered ∧ q.shift.Ordered

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded Bounds.Ordered; infer_instance

def Shape.Input (q : Shape) (x i j y k l : Int) :=
  q.start.Has x ∧ q.step.Has i ∧ q.delta.Has j ∧ q.finish.Has y ∧ q.stride.Has k ∧ q.shift.Has l

def Fits (n : Nat) (x i j y k l : Int) :=
  Word (i*j) ∧ Word (x+i*j) ∧ Word (k*l) ∧ Word (y+k*l) ∧
  0 ≤ x+i*j ∧ x+i*j < y+k*l ∧ y+k*l ≤ n

def Shape.Safe (q : Shape) :=
  q.value = q.expect ∧ ∀ x i j y k l, q.Input x i j y k l → Fits q.n x i j y k l

def bottom (a b : Bounds) := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def top (a b : Bounds) := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))

def Shape.Corners (q : Shape) :=
  q.value = q.expect ∧
  Word (bottom q.step q.delta) ∧ Word (top q.step q.delta) ∧
  Word (bottom q.stride q.shift) ∧ Word (top q.stride q.shift) ∧
  0 ≤ q.start.lo + bottom q.step q.delta ∧
  q.start.hi + top q.step q.delta < q.finish.lo + bottom q.stride q.shift ∧
  q.finish.hi + top q.stride q.shift ≤ q.n

instance (q : Shape) : Decidable q.Corners := by unfold Shape.Corners; infer_instance

theorem enclosed {a b : Bounds} {i j : Int} (x : a.Has i) (y : b.Has j) :
    bottom a b ≤ i*j ∧ i*j ≤ top a b := by
  have l := SignedSlice.span y.2.1 y.2.2 a.lo
  have h := SignedSlice.span y.2.1 y.2.2 a.hi
  have m := SignedSlice.span x.2.1 x.2.2 j
  rw [Int.mul_comm j a.lo,Int.mul_comm j a.hi,Int.mul_comm j i] at m
  unfold bottom top
  omega

theorem Shape.corners_safe {q : Shape} (bound : q.Bounded) (ok : q.Corners) : q.Safe := by
  obtain ⟨same,l,h,r,s,first,between,last⟩ := ok
  refine ⟨same,?_⟩
  rintro x i j y k d ⟨⟨_,x1,x2⟩,a,b,⟨_,y1,y2⟩,c,e⟩
  have lower := enclosed a b
  have upper := enclosed c e
  have tiny := bound.1
  unfold Fits Word at *
  omega

end Makoto.S1.DualSlice
