import Words

/-! A signed countdown multiplies each positive counter by a runtime
factor and accumulates it on a signed bias. The invariant widens the
permitted output range with each decrement. Contracts and ranking
expressions use mathematical integers, while operations check i64. -/
namespace Makoto.S1.SignedScale

structure Shape where
  cap : Int
  low : Int
  high : Int
  base : Int
  top : Int
  fall : Int
  rise : Int
  lower : Int
  upper : Int
  deriving DecidableEq

def Word (x : Int) := -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
instance (x : Int) : Decidable (Word x) := by unfold Word; infer_instance

namespace Shape

def Bounded (q : Shape) :=
  0 ≤ q.cap ∧ Word q.cap ∧ q.low ≤ q.high ∧ Word q.low ∧ Word q.high ∧
  q.base ≤ q.top ∧ Word q.base ∧ Word q.top ∧ 0 ≤ q.fall ∧ 0 ≤ q.rise

def Factor (q : Shape) (f : Int) := q.low ≤ f ∧ f ≤ q.high

def Input (q : Shape) (n f b : Int) :=
  0 ≤ n ∧ n ≤ q.cap ∧ q.Factor f ∧ q.base ≤ b ∧ b ≤ q.top

def Inv (q : Shape) (n y : Int) :=
  0 ≤ n ∧ n ≤ q.cap ∧ q.base - (q.cap-n)*q.fall ≤ y ∧ y ≤ q.top + (q.cap-n)*q.rise

def Post (q : Shape) (y : Int) := q.lower ≤ y ∧ y ≤ q.upper

def Step (q : Shape) (n f y : Int) :=
  Word (n*f) ∧ Word (n*f+y) ∧ Word (n-1) ∧ q.Inv (n-1) (n*f+y)

structure Safe (q : Shape) : Prop where
  advance : ∀ n f y, q.Factor f → q.Inv n y → Word y → 0 < n → q.Step n f y
  finish : ∀ y, q.Inv 0 y → Word y → q.Post y

-- Sufficient bounds at both extremes. In particular an overflow in
-- the product cannot be hidden by a cancelling initial bias.
def Corners (q : Shape) :=
  -q.fall ≤ q.cap * min 0 q.low ∧ q.cap * max 0 q.high ≤ q.rise ∧
  Word (q.cap * min 0 q.low) ∧ Word (q.cap * max 0 q.high) ∧
  Word (q.base - q.cap*q.fall) ∧ Word (q.top + q.cap*q.rise) ∧
  q.lower ≤ q.base - q.cap*q.fall ∧ q.top + q.cap*q.rise ≤ q.upper

instance (q : Shape) : Decidable q.Bounded := by unfold Bounded; infer_instance
instance (q : Shape) : Decidable q.Corners := by unfold Corners; infer_instance

variable {q : Shape} {n f b y : Int}

theorem input_bounds (bound : q.Bounded) (pre : q.Input n f b) :
    Word n ∧ Word f ∧ Word b ∧ q.Inv n b := by
  obtain ⟨_,cap,_,lo,hi,_,base,top,fall,rise⟩ := bound
  obtain ⟨l,h,⟨a,c⟩,d,e⟩ := pre
  have dec := Int.mul_nonneg (show 0 ≤ q.cap-n by omega) fall
  have inc := Int.mul_nonneg (show 0 ≤ q.cap-n by omega) rise
  unfold Word at *
  unfold Inv
  omega

theorem corners_safe (bound : q.Bounded) (corners : q.Corners) : q.Safe := by
  obtain ⟨_,cap,_,_,_,_,_,_,fall,rise⟩ := bound
  obtain ⟨left,right,lo,hi,bot,top,p,r⟩ := corners
  constructor
  · rintro n f y ⟨hf,fg⟩ ⟨_,limit,lower,upper⟩ _ pos
    have ml := Int.mul_le_mul_of_nonneg_left (show min 0 q.low ≤ f by omega)
      (show 0 ≤ n by omega)
    have mh := Int.mul_le_mul_of_nonneg_left (show f ≤ max 0 q.high by omega)
      (show 0 ≤ n by omega)
    have dl := Int.mul_nonneg (show 0 ≤ q.cap-n by omega) (show 0 ≤ -(min 0 q.low) by omega)
    have dh := Int.mul_nonneg (show 0 ≤ q.cap-n by omega) (show 0 ≤ max 0 q.high by omega)
    rw [Int.mul_neg,Int.sub_mul] at dl
    rw [Int.sub_mul] at dh
    have floor := Int.mul_nonneg (show 0 ≤ n-1 by omega) fall
    have ceil := Int.mul_nonneg (show 0 ≤ n-1 by omega) rise
    simp only [Step,Inv,Word,Int.sub_mul,Int.one_mul] at *
    omega
  · intro y inv _
    simp only [Inv,Int.sub_zero] at inv
    unfold Post
    omega

end Shape
end Makoto.S1.SignedScale
