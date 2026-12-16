import Lean

/- Independent model of the byte comparison used by SM4-CCM and SM4-GCM.
   Inputs are initialized byte reads. Offsets and lengths are natural numbers.
   We assume the source word operations and the supplied slice lengths.
   The theorems concern results, not time or machine instructions. -/
namespace TagComparison

abbrev Byte := BitVec 8
abbrev Bytes := Nat → Byte

-- The subtraction wraps at eight bits.
def equalBit (x : Byte) : Byte := ((x ||| (0 - x)) >>> 7) ^^^ 1

-- Exhaust just the 256 possible values of the final difference.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem equalBit_exact : ∀ x : Byte, equalBit x = 1 ↔ x = 0#8 := by
  decide +kernel

def differences (a b : Bytes) (i j : Nat) : Nat → Byte
  | 0 => 0
  | n + 1 => differences a b i j n ||| (a (i + n) ^^^ b (j + n))

theorem differences_zero (a b : Bytes) (i j n : Nat) :
    differences a b i j n = 0#8 ↔ ∀ k < n, a (i + k) = b (j + k) := by
  induction n with
  | zero => simp [differences]
  | succ n ih =>
    rw [differences, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ih]
    constructor
    · rintro ⟨previous, last⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
      · exact previous k h
      · exact h.symm ▸ last
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

-- The bounds are mathematical sums. A caller must check the two
-- subtractions before using fixed-width offsets for these reads.
def accept (computed wire : Bytes) (available start width : Nat) : Prop :=
  start + width ≤ available ∧ equalBit (differences computed wire 0 start width) = 1

theorem tag_exact (computed wire : Bytes) (available start width : Nat) :
    accept computed wire available start width ↔
      start + width ≤ available ∧ ∀ k < width, computed k = wire (start + k) := by
  simp only [accept, equalBit_exact, differences_zero, Nat.zero_add]

theorem changed_byte (computed wire : Bytes) (available start width k : Nat)
    (inTag : k < width) (different : computed k ≠ wire (start + k)) :
    ¬ accept computed wire available start width := by
  intro ok
  exact different (((tag_exact ..).mp ok).2 k inTag)

-- The length field of CCM has 15 minus the nonce length octets.
def unencoded (size : Nat) : Nat → Nat
  | 0 => size
  | n + 1 => unencoded size n >>> 8

theorem shift_exact (size n : Nat) : unencoded size n = size / 256 ^ n := by
  induction n with
  | zero => simp [unencoded]
  | succ n ih =>
    rw [unencoded, ih, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ 256 n]

theorem fits (size n : Nat) : unencoded size n = 0 ↔ size < 256 ^ n := by
  rw [shift_exact]
  have h : 0 < 256 ^ n := Nat.pow_pos (by decide)
  exact Nat.div_eq_zero_iff_lt h

-- Model an unsigned shift followed by truncation to eight bits.
def octet (x shift : Nat) : Nat := (x >>> shift) % 256

def aadPrefix (n : Nat) : List Nat :=
  if n < 0xff00 then [octet n 8, octet n 0]
  else if n ≤ 0xffffffff then
    [255, 254, octet n 24, octet n 16, octet n 8, octet n 0]
  else
    [255, 255, octet n 56, octet n 48, octet n 40, octet n 32,
     octet n 24, octet n 16, octet n 8, octet n 0]

-- Read the first two bytes to select the width without knowing the input
-- length. Preserve all bytes after the selected field.
def readAAD : List Nat → Option (Nat × List Nat)
  | a :: b :: rest =>
    if a < 255 then some (256 * a + b, rest)
    else if a = 255 ∧ b = 254 ∧ 4 ≤ rest.length then
      some ((rest.take 4).foldl (fun x y => 256 * x + y) 0, rest.drop 4)
    else if a = 255 ∧ b = 255 ∧ 8 ≤ rest.length then
      some ((rest.take 8).foldl (fun x y => 256 * x + y) 0, rest.drop 8)
    else none
  | _ => none

theorem aad_roundtrip (n : Nat) (bound : n < 2 ^ 64) (tail : List Nat) :
    readAAD (aadPrefix n ++ tail) = some (n, tail) := by
  unfold aadPrefix
  split
  · have small : octet n 8 < 255 := by
      simp only [octet, Nat.shiftRight_eq_div_pow]
      omega
    simp [readAAD, small]
    simp only [octet, Nat.shiftRight_eq_div_pow]
    omega
  · split
    · simp [readAAD, octet, Nat.shiftRight_eq_div_pow]
      omega
    · simp [readAAD, octet, Nat.shiftRight_eq_div_pow]
      omega

theorem aad_unique (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (xs ys : List Nat) (same : aadPrefix a ++ xs = aadPrefix b ++ ys) :
    a = b ∧ xs = ys := by
  have equal := congrArg readAAD same
  simpa only [aad_roundtrip a ha, aad_roundtrip b hb, Option.some.injEq, Prod.mk.injEq] using equal

end TagComparison
