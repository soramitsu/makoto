import Makoto.Prelude
import Makoto.Proof.WordSimp
import Init.Data.BitVec.Lemmas
import Init.Data.Int.Bitwise.Lemmas

namespace Makoto.Word

/-- Doubled bounds also give the singleton signed range at width zero. -/
def InRange (n : Nat) (signed : Bool) (x : Int) : Prop :=
  if signed then -(2 ^ n) ≤ 2 * x ∧ 2 * x < 2 ^ n
  else 0 ≤ x ∧ x < 2 ^ n

theorem ofBits_range (s : Bool) (b : BitVec n) : InRange n s (ofBits s b) := by
  cases s
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr b.isLt⟩
  · exact ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt⟩

theorem band_range (n : Nat) (s : Bool) (x y : Int) : InRange n s (band n s x y) :=
  ofBits_range s _

theorem bor_range (n : Nat) (s : Bool) (x y : Int) : InRange n s (bor n s x y) :=
  ofBits_range s _

theorem bxor_range (n : Nat) (s : Bool) (x y : Int) : InRange n s (bxor n s x y) :=
  ofBits_range s _

theorem ofInt_ofBits (s : Bool) (b : BitVec n) : BitVec.ofInt n (ofBits s b) = b := by
  cases s <;> simp [ofBits]

@[makoto_word] theorem unsigned_wrap (n : Nat) (x : Int) :
    ofBits false (BitVec.ofInt n x) = x % 2 ^ n := by
  have h := Nat.two_pow_pos n
  change ((BitVec.ofInt n x).toNat : Int) = _
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  rfl

theorem signed_wrap (n : Nat) (x : Int) :
    ofBits true (BitVec.ofInt (n+1) x) = (x + 2 ^ n) % 2 ^ (n+1) - 2 ^ n := by
  change (BitVec.ofInt (n+1) x).toInt = _
  rw [BitVec.toInt_ofInt, Int.bmod_eq_iff (Nat.two_pow_pos _)]
  have pos : (0 : Int) < 2^n := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  have hm : (2 : Int) ^ (n+1) = 2 ^ n * 2 := Int.pow_succ ..
  have hlo := Int.emod_nonneg (x + 2^n) (b := (2 : Int)^(n+1)) (by omega)
  have hhi := Int.emod_lt_of_pos (x + 2^n) (b := (2 : Int)^(n+1)) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · change -((2 : Int)^(n+1) / 2) ≤ _
    omega
  · change _ < ((2 : Int)^(n+1) + 1) / 2
    omega
  · have h := Int.dvd_emod_sub_self (x := x + 2^n) (m := (2 : Int)^(n+1))
    rw [show (x + 2^n) % 2^(n+1) - 2^n - x = (x + 2^n) % 2^(n+1) - (x + 2^n) by omega]
    exact h

@[makoto_word] theorem signed_wrap_of_pos (n : Nat) (x : Int) (hn : 0 < n) :
    ofBits true (BitVec.ofInt n x) = (x + 2^(n-1)) % 2^n - 2^(n-1) := by
  cases n with
  | zero => omega
  | succ k => exact signed_wrap k x

theorem ofBits_ofInt_eq (hx : InRange n s x) : ofBits s (BitVec.ofInt n x) = x := by
  cases s
  · exact (unsigned_wrap n x).trans (Int.emod_eq_of_lt hx.1 hx.2)
  · change (BitVec.ofInt n x).toInt = x
    apply (BitVec.toInt_ofInt x).trans
    apply Int.bmod_eq_of_le_mul_two
    · change -((2 : Int)^n) ≤ x * 2
      have := hx.1
      omega
    · change x * 2 < (2 : Int)^n
      have := hx.2
      omega

/-- Bounds in the inclusive form emitted for machine integers. -/
theorem InRange.bounds (h : InRange n s x) :
    (if s then -((2^n : Int) / 2) else 0) ≤ x ∧
    x ≤ (if s then ((2^n : Int) - 1) / 2 else 2^n - 1) := by
  cases s <;> simp [InRange] at h ⊢ <;> omega

@[makoto_word] theorem le_band {n : Nat} {s : Bool} {a x y : Int}
    (h : a ≤ (if s then -((2^n : Int) / 2) else 0)) : a ≤ band n s x y :=
  Int.le_trans h (band_range ..).bounds.1

@[makoto_word] theorem band_le {n : Nat} {s : Bool} {x y b : Int}
    (h : (if s then ((2^n : Int) - 1) / 2 else 2^n - 1) ≤ b) : band n s x y ≤ b :=
  Int.le_trans (band_range ..).bounds.2 h

@[makoto_word] theorem le_bor {n : Nat} {s : Bool} {a x y : Int}
    (h : a ≤ (if s then -((2^n : Int) / 2) else 0)) : a ≤ bor n s x y :=
  Int.le_trans h (bor_range ..).bounds.1

@[makoto_word] theorem bor_le {n : Nat} {s : Bool} {x y b : Int}
    (h : (if s then ((2^n : Int) - 1) / 2 else 2^n - 1) ≤ b) : bor n s x y ≤ b :=
  Int.le_trans (bor_range ..).bounds.2 h

@[makoto_word] theorem le_bxor {n : Nat} {s : Bool} {a x y : Int}
    (h : a ≤ (if s then -((2^n : Int) / 2) else 0)) : a ≤ bxor n s x y :=
  Int.le_trans h (bxor_range ..).bounds.1

@[makoto_word] theorem bxor_le {n : Nat} {s : Bool} {x y b : Int}
    (h : (if s then ((2^n : Int) - 1) / 2 else 2^n - 1) ≤ b) : bxor n s x y ≤ b :=
  Int.le_trans (bxor_range ..).bounds.2 h

theorem band_comm (n : Nat) (s : Bool) (x y : Int) : band n s x y = band n s y x :=
  congrArg (ofBits s) (BitVec.and_comm ..)

theorem bor_comm (n : Nat) (s : Bool) (x y : Int) : bor n s x y = bor n s y x :=
  congrArg (ofBits s) (BitVec.or_comm ..)

theorem bxor_comm (n : Nat) (s : Bool) (x y : Int) : bxor n s x y = bxor n s y x :=
  congrArg (ofBits s) (BitVec.xor_comm ..)

theorem band_assoc (n : Nat) (s : Bool) (x y z : Int) :
    band n s (band n s x y) z = band n s x (band n s y z) := by
  simp only [band, ofInt_ofBits, BitVec.and_assoc]

theorem bor_assoc (n : Nat) (s : Bool) (x y z : Int) :
    bor n s (bor n s x y) z = bor n s x (bor n s y z) := by
  simp only [bor, ofInt_ofBits, BitVec.or_assoc]

theorem bxor_assoc (n : Nat) (s : Bool) (x y z : Int) :
    bxor n s (bxor n s x y) z = bxor n s x (bxor n s y z) := by
  simp only [bxor, ofInt_ofBits, BitVec.xor_assoc]

@[makoto_word] theorem band_zero (n : Nat) (s : Bool) (x : Int) : band n s x 0 = 0 := by
  cases s <;> simp [band, ofBits]

@[makoto_word] theorem bor_zero (n : Nat) (s : Bool) (x : Int) :
    bor n s x 0 = ofBits s (BitVec.ofInt n x) := by simp [bor]

@[makoto_word] theorem bxor_zero (n : Nat) (s : Bool) (x : Int) :
    bxor n s x 0 = ofBits s (BitVec.ofInt n x) := by simp [bxor]

@[makoto_word] theorem band_allOnes (n : Nat) (s : Bool) (x : Int) :
    band n s x (ofBits s (BitVec.allOnes n)) = ofBits s (BitVec.ofInt n x) := by
  simp [band, ofInt_ofBits]

@[makoto_word] theorem bor_allOnes (n : Nat) (s : Bool) (x : Int) :
    bor n s x (ofBits s (BitVec.allOnes n)) = ofBits s (BitVec.allOnes n) := by
  simp [bor, ofInt_ofBits]

@[makoto_word] theorem bxor_allOnes (n : Nat) (s : Bool) (x : Int) :
    bxor n s x (ofBits s (BitVec.allOnes n)) = ofBits s (~~~(BitVec.ofInt n x)) := by
  simp [bxor, ofInt_ofBits]

theorem allOnes_unsigned (n : Nat) : ofBits false (BitVec.allOnes n) = 2 ^ n - 1 := by
  change ((BitVec.allOnes n).toNat : Int) = _
  rw [BitVec.toNat_allOnes]
  have := Nat.two_pow_pos n
  change ((2^n - 1 : Nat) : Int) = ((2^n : Nat) : Int) - 1
  omega

theorem allOnes_signed (hn : 0 < n) : ofBits true (BitVec.allOnes n) = -1 := by
  change (BitVec.allOnes n).toInt = _
  simp [hn]

@[makoto_word] theorem ofBits_not_unsigned (b : BitVec n) :
    ofBits false (~~~b) = 2 ^ n - 1 - ofBits false b := by
  change ((~~~b).toNat : Int) = ((2^n : Nat) : Int) - 1 - b.toNat
  rw [BitVec.toNat_not]
  have := b.isLt
  omega

@[makoto_word] theorem ofBits_not_signed (b : BitVec n) (hn : 0 < n) :
    ofBits true (~~~b) = -ofBits true b - 1 := by
  change (~~~b).toInt = -b.toInt - 1
  have := b.isLt
  simp only [BitVec.toInt_eq_msb_cond, BitVec.msb_not, BitVec.toNat_not, hn]
  cases b.msb <;> simp [-Int.natCast_pow] <;> omega

-- A1 prints an all-ones mask as an integer literal. These rules match the
-- operand first and verify its value after the width and sign are known.
private theorem literal_allOnes (n : Nat) (s : Bool) (m : Int) (hn : 0 < n)
    (hm : m = (if s then -1 else 2^n - 1)) : m = ofBits s (BitVec.allOnes n) := by
  cases s
  · exact hm.trans (allOnes_unsigned n).symm
  · exact hm.trans (allOnes_signed hn).symm

@[makoto_word] theorem band_allOnes_literal (n : Nat) (s : Bool) (x m : Int)
    (hn : 0 < n) (hm : m = (if s then -1 else 2^n - 1)) :
    band n s x m = ofBits s (BitVec.ofInt n x) := by
  rw [literal_allOnes n s m hn hm, band_allOnes]

@[makoto_word] theorem bor_allOnes_literal (n : Nat) (s : Bool) (x m : Int)
    (hn : 0 < n) (hm : m = (if s then -1 else 2^n - 1)) : bor n s x m = m := by
  rw [literal_allOnes n s m hn hm, bor_allOnes]

@[makoto_word] theorem bxor_allOnes_literal (n : Nat) (s : Bool) (x m : Int)
    (hn : 0 < n) (hm : m = (if s then -1 else 2^n - 1)) :
    bxor n s x m = ofBits s (~~~(BitVec.ofInt n x)) := by
  rw [literal_allOnes n s m hn hm, bxor_allOnes]

@[makoto_word] theorem bxor_cancel (n : Nat) (s : Bool) (x m : Int) :
    bxor n s (bxor n s x m) m = ofBits s (BitVec.ofInt n x) := by
  simp only [bxor, ofInt_ofBits, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem bxor_involution (hx : InRange n s x) (m : Int) :
    bxor n s (bxor n s x m) m = x := (bxor_cancel ..).trans (ofBits_ofInt_eq hx)

attribute [makoto_word] Int.tdiv_eq_ediv_of_nonneg Int.tmod_eq_emod_of_nonneg

@[makoto_word] theorem tdiv_of_neg {x y : Int} (hx : x < 0) :
    x.tdiv y = -((-x) / y) := by
  rw [← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -x), Int.neg_tdiv, Int.neg_neg]

@[makoto_word] theorem tmod_of_neg {x y : Int} (hx : x < 0) :
    x.tmod y = -((-x) % y) := by
  rw [← Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ -x), Int.neg_tmod, Int.neg_neg]

theorem pow2_pos (k : Int) : 0 < pow2 k := Int.ofNat_lt.mpr (Nat.two_pow_pos k.toNat)

@[makoto_word] theorem pow2_ofNat (k : Nat) : pow2 (k : Int) = 2 ^ k := rfl

theorem shl_eq (x k : Int) : x * pow2 k = x <<< k.toNat :=
  (Int.shiftLeft_eq x k.toNat).symm

theorem shr_eq (x k : Int) : x / pow2 k = x >>> k.toNat :=
  (Int.shiftRight_eq_div_pow x k.toNat).symm

theorem shr_signed (b : BitVec n) (k : Int) :
    ofBits true b / pow2 k = ofBits true (b.sshiftRight k.toNat) :=
  (shr_eq ..).trans BitVec.toInt_sshiftRight.symm

theorem shr_unsigned (b : BitVec n) (k : Int) :
    ofBits false b / pow2 k = ofBits false (b >>> k.toNat) := by
  change (b.toNat : Int) / ((2 ^ k.toNat : Nat) : Int) = _
  rw [← Int.natCast_ediv]
  exact congrArg Int.ofNat (Nat.shiftRight_eq_div_pow _ _).symm

/-- Reading the low bits as a nonnegative residue. -/
theorem band_low_mask (w k : Nat) (x : Int) (hkw : k ≤ w) :
    band w false x (2 ^ k - 1) = x % 2 ^ k := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hkw
  have hmask : (BitVec.ofInt w (2 ^ k - 1)).toNat = 2^k - 1 := by
    rw [BitVec.toNat_ofInt]
    change ((((2^k : Nat) : Int) - 1) % ((2^w : Nat) : Int)).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  change (((BitVec.ofInt w x &&& BitVec.ofInt w (2^k-1)).toNat) : Int) = _
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod]
  change ofBits false (BitVec.ofInt w x) % 2^k = _
  rw [unsigned_wrap, Int.emod_emod_of_dvd]
  exact ⟨2^(w-k), by rw [← Int.pow_add, Nat.add_sub_of_le hkw]⟩

/-- Join two unsigned fields when the high field has already been shifted. -/
theorem bor_shifted_fields (w k : Nat) (hi lo : Int)
    (hlo : 0 ≤ lo) (hsmall : lo < 2^k) (hloWord : lo < 2^w)
    (hhi : 0 ≤ hi) (hhiWord : hi * 2^k < 2^w) :
    bor w false (hi * 2^k) lo = hi * 2^k + lo := by
  have hk : (0 : Int) < 2^k := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  have hprod : 0 ≤ hi * 2^k := Int.mul_nonneg hhi (by omega)
  change (((BitVec.ofInt w (hi * 2 ^ k) ||| BitVec.ofInt w lo).toNat) : Int) = _
  simp only [BitVec.toNat_or, BitVec.toNat_ofInt, Int.natCast_pow, Int.cast_ofNat_Int,
    Int.emod_eq_of_lt hlo hloWord, Int.emod_eq_of_lt hprod hhiWord, Int.toNat_mul hhi (Int.le_of_lt hk)]
  have hkn : ((2 : Int)^k).toNat = (2 : Nat)^k := rfl
  rw [hkn, Nat.mul_comm hi.toNat, ← Nat.two_pow_add_eq_or_of_lt (by omega : lo.toNat < (2 : Nat)^k)]
  simp [Int.toNat_of_nonneg hhi, Int.toNat_of_nonneg hlo, Int.mul_comm]

theorem shl_wrap (b : BitVec n) (k : Int) :
    ofBits false (b <<< k.toNat) = (ofBits false b * pow2 k) % 2 ^ n := by
  change (((b <<< k.toNat).toNat) : Int) = ((b.toNat : Int) * pow2 k) % _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Int.natCast_emod, Int.natCast_mul]
  rfl

theorem pow2_lt_two_pow {k : Int} {n : Nat} (hk : 0 ≤ k) (hn : k < n) :
    pow2 k < (2 : Int) ^ n := by
  apply Int.ofNat_lt.mpr
  exact Nat.pow_lt_pow_right (by decide) (by omega)

-- Literal forms emitted by the u16 codec.
@[makoto_word] theorem band_u16_low_byte (x : Int) : band 16 false x 255 = x % 256 :=
  band_low_mask 16 8 x (by decide)

@[makoto_word] theorem bor_u16_bytes (hi lo : Int) (hlo : 0 ≤ lo) (hlo' : lo ≤ 255)
    (hhi : 0 ≤ hi) (hhi' : hi ≤ 255) : bor 16 false (hi * 256) lo = hi * 256 + lo :=
  bor_shifted_fields 16 8 hi lo hlo (by omega) (by omega) hhi (by omega)

end Makoto.Word
