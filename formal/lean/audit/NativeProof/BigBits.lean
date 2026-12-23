import Makoto.Prelude
import audit.NativeProof.AxiomCheck

/-! The encoding of bitwise operations on `BigInt` and `BigUint` (A1 §6.1). `bit x i` is bit
`i` of the infinite two's-complement expansion of `x`. The theorems show that the fixed-width
operations at `width a b` compute the unbounded ones, and that the facts supplied with them
hold for all integers. -/
namespace NativeProof.BigBits

def bit (x : Int) (i : Nat) : Bool := decide (x / 2 ^ i % 2 = 1)

/-- `big_width` in `crates/ukehi/src/render.rs`. -/
def width (a b : Int) : Nat := (a * a + b * b + 1).toNat

private theorem square_bound (a : Int) : (a.natAbs : Int) ≤ a * a := by
  have : a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by simp
  rw [this]
  exact Int.ofNat_le.mpr (Nat.le_mul_self _)

private theorem square_nonneg (a : Int) : 0 ≤ a * a :=
  Int.le_trans (Int.natCast_nonneg _) (square_bound a)

private theorem fits_of (a s : Int) (h : (a.natAbs : Int) ≤ s) :
    -2 ^ ((s + 1).toNat - 1) ≤ a ∧ a < 2 ^ ((s + 1).toNat - 1) := by
  have power : s.toNat < 2 ^ s.toNat := Nat.lt_two_pow_self
  have cast : ((2 ^ s.toNat : Nat) : Int) = 2 ^ s.toNat := by simp
  have eq : (s + 1).toNat - 1 = s.toNat := by omega
  rw [eq]
  omega

theorem width_fits (a b : Int) :
    0 < width a b ∧
    (-2 ^ (width a b - 1) ≤ a ∧ a < 2 ^ (width a b - 1)) ∧
    (-2 ^ (width a b - 1) ≤ b ∧ b < 2 ^ (width a b - 1)) := by
  have ha := square_nonneg a
  have hb := square_nonneg b
  have la := square_bound a
  have lb := square_bound b
  refine ⟨by unfold width; omega, fits_of a _ (by omega), fits_of b _ (by omega)⟩

private theorem exact_left (a b : Int) : (BitVec.ofInt (width a b) a).toInt = a :=
  let h := width_fits a b
  BitVec.toInt_ofInt_eq_self h.1 h.2.1.1 h.2.1.2

private theorem exact_right (a b : Int) : (BitVec.ofInt (width a b) b).toInt = b :=
  let h := width_fits a b
  BitVec.toInt_ofInt_eq_self h.1 h.2.2.1 h.2.2.2

/-- A fixed-width value read as signed repeats its top bit forever. -/
theorem bit_toInt {w : Nat} (v : BitVec w) (i : Nat) :
    bit v.toInt i = if i < w then v.getLsbD i else v.msb := by
  have bound := v.isLt
  have low : ((v.toNat : Int) / 2 ^ i % 2 = 1) ↔ v.getLsbD i = true := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
    have : ((v.toNat : Int) / 2 ^ i % 2) = ((v.toNat / 2 ^ i % 2 : Nat) : Int) := by simp
    rw [this]
    omega
  unfold bit
  rw [BitVec.toInt_eq_msb_cond]
  by_cases inside : i < w
  · simp only [inside, if_true]
    by_cases top : v.msb = true
    · simp only [top, if_true]
      obtain ⟨m, eq⟩ : ∃ m, w = i + (m + 1) := ⟨w - i - 1, by omega⟩
      have split : ((v.toNat : Int) - ((2 ^ w : Nat) : Int)) = v.toNat + 2 ^ i * (-(2 ^ m * 2)) := by
        have : ((2 ^ w : Nat) : Int) = 2 ^ i * (2 ^ m * 2) := by
          rw [show 2 ^ w = 2 ^ i * (2 ^ m * 2) by rw [eq, Nat.pow_add, Nat.pow_succ]]
          simp
        rw [this, Int.mul_neg, Int.sub_eq_add_neg]
      rw [split, Int.add_mul_ediv_left _ _ (by exact Int.ne_of_gt (Int.pow_pos (by decide)))]
      have : ((v.toNat : Int) / 2 ^ i + -(2 ^ m * 2)) % 2 = (v.toNat : Int) / 2 ^ i % 2 := by omega
      rw [this]
      exact Bool.eq_iff_iff.mpr (by simpa using low)
    · simp only [top]
      exact Bool.eq_iff_iff.mpr (by simpa using low)
  · simp only [inside, if_false]
    have grow : (2 ^ w : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have cast : ((2 ^ i : Nat) : Int) = 2 ^ i := by simp
    have pos : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
    by_cases top : v.msb = true
    · simp only [top, if_true]
      have : ((v.toNat : Int) - ((2 ^ w : Nat) : Int)) / 2 ^ i = -1 := by
        apply Int.le_antisymm
        · exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul pos (by omega))
        · exact Int.le_ediv_of_mul_le pos (by omega)
      rw [this]
      decide
    · simp only [top]
      have : (v.toNat : Int) / 2 ^ i = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp [this]

private theorem bits (a b : Int) (op : BitVec (width a b) → BitVec (width a b) → BitVec (width a b))
    (f : Bool → Bool → Bool)
    (low : ∀ x y i, i < width a b → (op x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i))
    (top : ∀ x y, (op x y).msb = f x.msb y.msb) (i : Nat) :
    bit (op (BitVec.ofInt _ a) (BitVec.ofInt _ b)).toInt i = f (bit a i) (bit b i) := by
  have ha := bit_toInt (BitVec.ofInt (width a b) a) i
  have hb := bit_toInt (BitVec.ofInt (width a b) b) i
  rw [exact_left] at ha
  rw [exact_right] at hb
  rw [bit_toInt, ha, hb]
  by_cases inside : i < width a b
  · simp only [inside, if_true]; exact low _ _ _ inside
  · simp only [inside, if_false]; exact top _ _

theorem and_bits (a b : Int) (i : Nat) :
    bit (Makoto.band (width a b) true a b) i = (bit a i && bit b i) :=
  bits a b (· &&& ·) and (by intros; simp) (by intros; simp) i

theorem or_bits (a b : Int) (i : Nat) :
    bit (Makoto.bor (width a b) true a b) i = (bit a i || bit b i) :=
  bits a b (· ||| ·) or (by intros; simp) (by intros; simp) i

theorem xor_bits (a b : Int) (i : Nat) :
    bit (Makoto.bxor (width a b) true a b) i = (bit a i ^^ bit b i) :=
  bits a b (· ^^^ ·) Bool.xor (by intros; simp) (by intros; simp) i

theorem not_bits (a : Int) (i : Nat) : bit (-a - 1) i = !bit a i := by
  have pos : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
  have quotient : (-a - 1) / 2 ^ i = -(a / 2 ^ i) - 1 := by
    have e := Int.emod_add_mul_ediv a (2 ^ i)
    have l := Int.emod_nonneg a (Int.ne_of_gt pos)
    have h := Int.emod_lt_of_pos a pos
    have : -a - 1 = (2 ^ i - 1 - a % 2 ^ i) + 2 ^ i * (-(a / 2 ^ i) - 1) := by
      rw [Int.mul_sub, Int.mul_neg]
      omega
    rw [this, Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  unfold bit
  rw [quotient]
  by_cases h : a / 2 ^ i % 2 = 1
  · have : ¬(-(a / 2 ^ i) - 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (-(a / 2 ^ i) - 1) % 2 = 1 := by omega
    simp [h, this]

theorem shift_right_bits (a : Int) (k i : Nat) : bit (a / 2 ^ k) i = bit a (i + k) := by
  unfold bit
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide))), ← Int.pow_add, Nat.add_comm]

theorem shift_left_bits (a : Int) (k i : Nat) : bit (a * 2 ^ k) (i + k) = bit a i := by
  unfold bit
  rw [Nat.add_comm, Int.pow_add, ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide))),
    Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.pow_pos (by decide)))]

/-! ## The supplied facts -/

private theorem nonneg_msb {w : Nat} (v : BitVec w) (h : 0 ≤ v.toInt) :
    v.msb = false ∧ v.toInt = v.toNat := by
  have m : v.msb = false := by rw [BitVec.msb_eq_toInt]; simpa using h
  exact ⟨m, by rw [BitVec.toInt_eq_msb_cond, m]; simp⟩

private theorem or_le_add (x y : Nat) : x ||| y ≤ x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x step =>
    by_cases zero : x = 0
    · simp [zero]
    · have half := step (x / 2) (by omega) (y / 2)
      have high := Nat.or_div_two (a := x) (b := y)
      have low := Nat.or_mod_two_eq_one (a := x) (b := y)
      omega

private theorem xor_le_add (x y : Nat) : x ^^^ y ≤ x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x step =>
    by_cases zero : x = 0
    · simp [zero]
    · have half := step (x / 2) (by omega) (y / 2)
      have high := Nat.xor_div_two (a := x) (b := y)
      have low := Nat.xor_mod_two_eq_one (a := x) (b := y)
      omega

private theorem left_value (a b : Int) (h : 0 ≤ a) :
    (BitVec.ofInt (width a b) a).msb = false ∧ ((BitVec.ofInt (width a b) a).toNat : Int) = a := by
  have e := nonneg_msb (BitVec.ofInt (width a b) a) (by rw [exact_left]; exact h)
  exact ⟨e.1, by rw [← e.2, exact_left]⟩

private theorem right_value (a b : Int) (h : 0 ≤ b) :
    (BitVec.ofInt (width a b) b).msb = false ∧ ((BitVec.ofInt (width a b) b).toNat : Int) = b := by
  have e := nonneg_msb (BitVec.ofInt (width a b) b) (by rw [exact_right]; exact h)
  exact ⟨e.1, by rw [← e.2, exact_right]⟩

theorem and_facts (a b : Int) :
    let d := Makoto.band (width a b) true a b
    (0 ≤ a → 0 ≤ d ∧ d ≤ a) ∧ (0 ≤ b → 0 ≤ d ∧ d ≤ b) := by
  constructor <;> intro h
  · have v := left_value a b h
    have m : (BitVec.ofInt (width a b) a &&& BitVec.ofInt (width a b) b).msb = false := by simp [v.1]
    have le := Nat.and_le_left (n := (BitVec.ofInt (width a b) a).toNat) (m := (BitVec.ofInt (width a b) b).toNat)
    simp only [Makoto.band, Makoto.ofBits, if_true, BitVec.toInt_eq_msb_cond, m, BitVec.toNat_and]
    simp only [Bool.false_eq_true, if_false]
    omega
  · have v := right_value a b h
    have m : (BitVec.ofInt (width a b) a &&& BitVec.ofInt (width a b) b).msb = false := by simp [v.1]
    have le := Nat.and_le_right (n := (BitVec.ofInt (width a b) a).toNat) (m := (BitVec.ofInt (width a b) b).toNat)
    simp only [Makoto.band, Makoto.ofBits, if_true, BitVec.toInt_eq_msb_cond, m, BitVec.toNat_and]
    simp only [Bool.false_eq_true, if_false]
    omega

theorem or_facts (a b : Int) (h : 0 ≤ a ∧ 0 ≤ b) :
    let d := Makoto.bor (width a b) true a b
    (a ≤ d ∧ b ≤ d) ∧ d ≤ a + b := by
  have va := left_value a b h.1
  have vb := right_value a b h.2
  have m : (BitVec.ofInt (width a b) a ||| BitVec.ofInt (width a b) b).msb = false := by simp [va.1, vb.1]
  have l := Nat.left_le_or (n := (BitVec.ofInt (width a b) a).toNat) (m := (BitVec.ofInt (width a b) b).toNat)
  have r := Nat.right_le_or (n := (BitVec.ofInt (width a b) a).toNat) (m := (BitVec.ofInt (width a b) b).toNat)
  have s := or_le_add (BitVec.ofInt (width a b) a).toNat (BitVec.ofInt (width a b) b).toNat
  simp only [Makoto.bor, Makoto.ofBits, if_true, BitVec.toInt_eq_msb_cond, m, BitVec.toNat_or]
  simp only [Bool.false_eq_true, if_false]
  omega

theorem xor_facts (a b : Int) (h : 0 ≤ a ∧ 0 ≤ b) :
    let d := Makoto.bxor (width a b) true a b
    0 ≤ d ∧ d ≤ a + b := by
  have va := left_value a b h.1
  have vb := right_value a b h.2
  have m : (BitVec.ofInt (width a b) a ^^^ BitVec.ofInt (width a b) b).msb = false := by simp [va.1, vb.1]
  have s := xor_le_add (BitVec.ofInt (width a b) a).toNat (BitVec.ofInt (width a b) b).toNat
  simp only [Makoto.bxor, Makoto.ofBits, if_true, BitVec.toInt_eq_msb_cond, m, BitVec.toNat_xor]
  simp only [Bool.false_eq_true, if_false]
  omega

private theorem power_positive (k : Int) : 1 ≤ Makoto.pow2 k := by
  have : 0 < (2 : Int) ^ k.toNat := Int.pow_pos (by decide)
  unfold Makoto.pow2
  omega

theorem shift_left_facts (a k : Int) :
    (0 ≤ a → a ≤ a * Makoto.pow2 k) ∧ (a ≤ 0 → a * Makoto.pow2 k ≤ a) := by
  have p := power_positive k
  constructor <;> intro h
  · simpa using Int.mul_le_mul_of_nonneg_left p h
  · simpa using Int.mul_le_mul_of_nonpos_left h p

theorem shift_right_facts (a k : Int) :
    (0 ≤ a → 0 ≤ a / Makoto.pow2 k ∧ a / Makoto.pow2 k ≤ a) ∧
    (a < 0 → a ≤ a / Makoto.pow2 k ∧ a / Makoto.pow2 k < 0) := by
  have p := power_positive k
  constructor <;> intro h
  · exact ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self _ h⟩
  · refine ⟨Int.le_ediv_of_mul_le (by omega) ?_, Int.ediv_neg_of_neg_of_pos h (by omega)⟩
    simpa using Int.mul_le_mul_of_nonpos_left (Int.le_of_lt h) p

/-- A literal mask `2^k - 1` is rendered as the Euclidean remainder, also for negative `a`. -/
theorem mask (a : Int) (k : Nat) :
    Makoto.band (width a (2 ^ k - 1)) true a (2 ^ k - 1) = a % 2 ^ k := by
  have pos : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have cast : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  have small : k < 2 ^ k := Nat.lt_two_pow_self
  have v := right_value a (2 ^ k - 1) (by omega)
  have le : k ≤ width a (2 ^ k - 1) := by
    have ha := square_nonneg a
    have hb := square_bound (2 ^ k - 1)
    unfold width
    omega
  generalize width a (2 ^ k - 1) = w at v le ⊢
  have y : (BitVec.ofInt w (2 ^ k - 1)).toNat = 2 ^ k - 1 := by omega
  have m : (BitVec.ofInt w a &&& BitVec.ofInt w (2 ^ k - 1)).msb = false := by simp [v.1]
  simp only [Makoto.band, Makoto.ofBits, if_true, BitVec.toInt_eq_msb_cond, m, BitVec.toNat_and]
  simp only [Bool.false_eq_true, if_false]
  rw [y, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, BitVec.toNat_ofInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos w)))),
    ← cast]
  exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le))

end NativeProof.BigBits

run_cmd
  for name in [`NativeProof.BigBits.width_fits, `NativeProof.BigBits.bit_toInt,
      `NativeProof.BigBits.and_bits, `NativeProof.BigBits.or_bits, `NativeProof.BigBits.xor_bits,
      `NativeProof.BigBits.not_bits, `NativeProof.BigBits.shift_right_bits,
      `NativeProof.BigBits.shift_left_bits, `NativeProof.BigBits.and_facts,
      `NativeProof.BigBits.or_facts, `NativeProof.BigBits.xor_facts,
      `NativeProof.BigBits.shift_left_facts, `NativeProof.BigBits.shift_right_facts,
      `NativeProof.BigBits.mask] do
    checkNativeProofAxioms name
