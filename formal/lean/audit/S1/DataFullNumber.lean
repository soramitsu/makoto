import DataStore

/-! Machine integer operations of kotowari/01-language.md §6.1 on exact
    integers. Every definition and theorem is stated for an arbitrary width
    and signedness, then used at the eleven Core integer types. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `invalid` marks an ill-formed access or operation. `limit` and `trapped`
    belong to the driver. The other classes are the language's faults. -/
inductive Fault where
  | invalid | bounds | overflow | divZero | shift | variant | unreachable | limit | trapped
  deriving Repr, DecidableEq

abbrev X := Except Fault

/-- The mathematical range of a type of width `w`. -/
def Fits (sg : Bool) (w : Nat) (x : Int) : Prop :=
  if sg then -(2:Int)^w ≤ 2*x ∧ 2*x < (2:Int)^w else 0 ≤ x ∧ x < (2:Int)^w

instance (sg : Bool) (w : Nat) (x : Int) : Decidable (Fits sg w x) := by
  unfold Fits
  infer_instance

/-- Reduce modulo `2^w` and reinterpret in the type. -/
def wrap (sg : Bool) (w : Nat) (x : Int) : Int :=
  let r := x % (2:Int)^w
  if sg = true ∧ (2:Int)^w ≤ 2*r then r - (2:Int)^w else r

/-- The two's complement word as a natural number below `2^w`. -/
def word (w : Nat) (x : Int) : Nat := (x % (2:Int)^w).toNat

/-- The value read from a word at the type's width. -/
def value (sg : Bool) {w : Nat} (b : BitVec w) : Int :=
  if sg then b.toInt else b.toNat

def lowest (sg : Bool) (w : Nat) (x : Int) : Prop := sg = true ∧ 2*x = -(2:Int)^w

instance (sg : Bool) (w : Nat) (x : Int) : Decidable (lowest sg w x) := by
  unfold lowest
  infer_instance

def exact (sg : Bool) (w : Nat) (x : Int) : X Int :=
  if Fits sg w x then .ok x else .error .overflow

def counted (w : Nat) (k : Int) (f : Nat → X Int) : X Int :=
  if 0 ≤ k ∧ k < w then f k.toNat else .error .shift

def divided (sg : Bool) (w : Nat) (a b q : Int) : X Int :=
  if b = 0 ∨ (lowest sg w a ∧ b = -1) then .error .divZero else .ok q

/-- The operators whose result has the type of the left operand. The right
    operand of a shift is its count. -/
def arith (sg : Bool) (w : Nat) (op : BinOp) (a b : Int) : X Int :=
  match op with
  | .Add => exact sg w (a+b)
  | .Sub => exact sg w (a-b)
  | .Mul => exact sg w (a*b)
  | .AddWrap => .ok (wrap sg w (a+b))
  | .SubWrap => .ok (wrap sg w (a-b))
  | .MulWrap => .ok (wrap sg w (a*b))
  | .Div => divided sg w a b (a.tdiv b)
  | .Rem => divided sg w a b (a.tmod b)
  | .Shl => counted w b fun k => exact sg w (a * (2:Int)^k)
  | .ShlWrap => counted w b fun k => .ok (wrap sg w (a * (2:Int)^k))
  | .Shr => counted w b fun k => .ok (a / (2:Int)^k)
  | .BitAnd => .ok (wrap sg w (word w a &&& word w b : Nat))
  | .BitOr => .ok (wrap sg w (word w a ||| word w b : Nat))
  | .BitXor => .ok (wrap sg w (word w a ^^^ word w b : Nat))
  | .Eq | .Ne | .Lt | .Le | .Gt | .Ge => .error .invalid

def complement (sg : Bool) (w : Nat) (a : Int) : Int := wrap sg w (2^w - 1 - word w a : Nat)

def convert (wrapping : Bool) (sg : Bool) (w : Nat) (a : Int) : X Int :=
  if wrapping then .ok (wrap sg w a) else exact sg w a

variable {sg : Bool} {w : Nat} {a b k r x y : Int}

theorem power (w : Nat) : 0 < (2:Int)^w := Int.pow_pos (by decide)

theorem rangeEq (t : IntTy) (n : Int) :
    Data.inRange t n = true ↔ Fits (Data.signed t) (Data.bits t) n := by
  unfold Data.inRange Fits
  cases Data.signed t <;> simp

theorem wrapFits (sg : Bool) (w : Nat) (x : Int) : Fits sg w (wrap sg w x) := by
  have pos := power w
  have lo := Int.emod_nonneg x (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos x pos
  cases sg <;> simp only [Fits,wrap,Bool.false_eq_true,false_and,true_and,if_false,if_true]
  · exact ⟨lo,hi⟩
  · split <;> omega

theorem wrapResidue (sg : Bool) (w : Nat) (x : Int) : (2:Int)^w ∣ wrap sg w x - x := by
  have key : wrap sg w x - x = -(x / (2:Int)^w) * (2:Int)^w ∨
      wrap sg w x - x = -(x / (2:Int)^w + 1) * (2:Int)^w := by
    have split := Int.emod_add_mul_ediv x ((2:Int)^w)
    rw [Int.mul_comm] at split
    simp only [Int.neg_mul,Int.add_mul,Int.one_mul]
    unfold wrap
    dsimp only
    split <;> omega
  rcases key with h | h <;> rw [h] <;> exact Int.dvd_mul_left ..

/-- The residue is the only value of the type congruent to `x`. -/
theorem residue : (Fits sg w r ∧ (2:Int)^w ∣ r - x) ↔ r = wrap sg w x := by
  constructor
  · rintro ⟨fit,cong⟩
    have other := wrapFits sg w x
    have both : (2:Int)^w ∣ r - wrap sg w x := by
      have := Int.dvd_sub cong (wrapResidue sg w x)
      rwa [show r - x - (wrap sg w x - x) = r - wrap sg w x by omega] at this
    have pos := power w
    have near : -(2:Int)^w < r - wrap sg w x ∧ r - wrap sg w x < (2:Int)^w := by
      cases sg <;> simp only [Fits,Bool.false_eq_true,if_false,if_true] at fit other <;> omega
    obtain ⟨c,eq⟩ := both
    rw [eq] at near
    have : c = 0 := by
      have up : c < 1 := Int.lt_of_mul_lt_mul_left (by simpa using near.2) (Int.le_of_lt pos)
      have down : -1 < c := Int.lt_of_mul_lt_mul_left (by simpa using near.1) (Int.le_of_lt pos)
      omega
    rw [this] at eq
    omega
  · rintro rfl
    exact ⟨wrapFits sg w x,wrapResidue sg w x⟩

theorem wrapSame (fit : Fits sg w x) : wrap sg w x = x :=
  (residue.mp ⟨fit,by simp⟩).symm

theorem wrapCong (h : (2:Int)^w ∣ x - y) : wrap sg w x = wrap sg w y :=
  residue.mp ⟨wrapFits sg w x,by
    have := Int.dvd_add (wrapResidue sg w x) h
    rwa [show wrap sg w x - x + (x - y) = wrap sg w x - y by omega] at this⟩

theorem castPower (w : Nat) : ((2^w : Nat) : Int) = (2:Int)^w := by simp

theorem valueFits (b : BitVec w) : Fits sg w (value sg b) := by
  have big := b.isLt
  have cast := castPower w
  cases sg <;> simp only [Fits,value,Bool.false_eq_true,if_false,if_true]
  · omega
  · rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega

/-- `wrap` is the reading of the word that `BitVec.ofInt` stores. -/
theorem wrapBits (sg : Bool) (w : Nat) (x : Int) : wrap sg w x = value sg (BitVec.ofInt w x) := by
  refine (residue.mp ⟨valueFits _,?_⟩).symm
  have pos := power w
  have cast := castPower w
  have nat : (((BitVec.ofInt w x).toNat : Nat) : Int) = x % (2:Int)^w := by
    rw [BitVec.toNat_ofInt,cast,Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt pos))]
  have low : (2:Int)^w ∣ x % (2:Int)^w - x := by
    have := Int.emod_add_mul_ediv x ((2:Int)^w)
    exact ⟨-(x / (2:Int)^w),by rw [Int.mul_neg]; omega⟩
  cases sg <;> simp only [value,Bool.false_eq_true,if_false,if_true]
  · rwa [nat]
  · rw [BitVec.toInt_eq_toNat_cond,cast,nat]
    split
    · exact low
    · have := Int.dvd_sub low (Int.dvd_refl ((2:Int)^w))
      rwa [show x % (2:Int)^w - x - (2:Int)^w = x % (2:Int)^w - (2:Int)^w - x by omega] at this

theorem wordBits (w : Nat) (x : Int) : word w x = (BitVec.ofInt w x).toNat := by
  rw [BitVec.toNat_ofInt,castPower]; rfl

theorem stored (fit : Fits sg w x) : value sg (BitVec.ofInt w x) = x := by
  rw [← wrapBits,wrapSame fit]

theorem reread (b : BitVec w) : BitVec.ofInt w (value sg b) = b := by
  cases sg <;> simp only [value,Bool.false_eq_true,if_false,if_true]
  · simp
  · exact BitVec.ofInt_toInt

theorem ofWord (n : Nat) (b : BitVec w) (h : b.toNat = n) : wrap sg w (n : Int) = value sg b := by
  rw [wrapBits,← h]
  simp

#print axioms residue
#print axioms wrapBits
#print axioms stored
#print axioms reread
end Makoto.S1.Raw.Full
