import Std

/-! CRC-16/IBM-3740 on bytes in wire order. The register starts at 0xffff,
uses polynomial 0x1021 most significant bit first, and has no final XOR. -/
namespace Norito.Crc16

abbrev Word := BitVec 16
abbrev Byte := BitVec 8

def bitStep (s : Word) : Word :=
  (s <<< (1 : Nat)) ^^^ (if s.getLsbD 15 then 0x1021 else 0)

def advance : Nat → Word → Word
  | 0, s => s
  | n+1, s => bitStep (advance n s)

def high (b : Byte) : Word := b.setWidth 16 <<< (8 : Nat)
def low (b : Byte) : Word := b.setWidth 16
def upper (s : Word) : Byte := s.extractLsb' 8 8
def lower (s : Word) : Byte := s.setWidth 8

/-- The eight bit iterations of the published Makoto and Rust recurrences. -/
def byteStep (s : Word) (b : Byte) : Word := advance 8 (s ^^^ high b)

/-- Table zero advances the byte placed in the high register. Each subsequent
table advances that remainder by one more zero byte. -/
def table : Nat → Byte → Word
  | 0, b => advance 8 (high b)
  | n+1, b => advance 8 (table n b)

def tableByte (s : Word) (b : Byte) : Word := (s <<< (8 : Nat)) ^^^ table 0 (upper s ^^^ b)

def tableFour (s : Word) (a b c d : Byte) : Word :=
  table 3 (upper s ^^^ a) ^^^ table 2 (lower s ^^^ b) ^^^ table 1 c ^^^ table 0 d

private theorem bitStep_xor (s t : Word) : bitStep (s ^^^ t) = bitStep s ^^^ bitStep t := by
  simp only [bitStep, BitVec.getLsbD_xor, BitVec.shiftLeft_xor_distrib]
  cases s.getLsbD 15 <;> cases t.getLsbD 15 <;> simp [Word] <;> try ac_rfl
  rw [show (s <<< 1 ^^^ 4129#16) ^^^ (t <<< 1 ^^^ 4129#16) =
      (s <<< 1 ^^^ t <<< 1) ^^^ (4129#16 ^^^ 4129#16) by ac_rfl]
  simp

theorem advance_xor (n : Nat) (s t : Word) : advance n (s ^^^ t) = advance n s ^^^ advance n t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance, ih, bitStep_xor]

private theorem high_xor (a b : Byte) : high (a ^^^ b) = high a ^^^ high b := by
  simp only [high, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]

private theorem split_word (s : Word) : s = low (lower s) ^^^ high (upper s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 8
  · simp [low, high, lower, upper, h, hi]
  · have le : 8 ≤ i := by omega
    have sub : i - 8 < 8 := by omega
    have eq : 8 + (i - 8) = i := by omega
    simp [low, high, lower, upper, h, hi, le, sub, eq]

-- Exhausting the 256 individual zero-extended input bytes is small enough
-- for kernel reduction. Linearity handles all registers and byte sequences.
set_option maxRecDepth 8192 in
private theorem advance_low_basis : ∀ i : Fin 256,
    advance 8 (low (BitVec.ofFin i)) = high (BitVec.ofFin i) := by decide +kernel

private theorem advance_low (b : Byte) : advance 8 (low b) = high b :=
  advance_low_basis b.toFin

private theorem high_lower (s : Word) : high (lower s) = s <<< (8 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 8
  · simp [high, hi, h]
  · have sub : i - 8 < 8 := by omega
    simp [high, lower, hi, h, sub]
    rfl

theorem tableByte_correct (s : Word) (b : Byte) : tableByte s b = byteStep s b := by
  unfold tableByte byteStep
  conv => rhs; arg 2; rw [split_word s, BitVec.xor_assoc, ← high_xor]
  rw [advance_xor, advance_low, high_lower, table]

theorem tableFour_correct (s : Word) (a b c d : Byte) :
    tableFour s a b c d = byteStep (byteStep (byteStep (byteStep s a) b) c) d := by
  unfold tableFour byteStep
  conv => rhs; rw [split_word s]
  simp only [table, high_xor, advance_xor, advance_low]
  ac_rfl

/-- Process four bytes per iteration, then the remaining zero to three bytes. -/
def sliced (s : Word) : List Byte → Word
  | a :: b :: c :: d :: tail => sliced (tableFour s a b c d) tail
  | tail => tail.foldl tableByte s

private theorem tail_correct (bs : List Byte) (s : Word) :
    bs.foldl tableByte s = bs.foldl byteStep s := by
  have eq : tableByte = byteStep := funext fun a => funext (tableByte_correct a)
  rw [eq]

theorem sliced_correct (s : Word) (bs : List Byte) : sliced s bs = bs.foldl byteStep s := by
  fun_induction sliced s bs <;> simp_all [tableFour_correct, tail_correct]

set_option maxRecDepth 8192 in
theorem check_value : sliced 0xffff [49,50,51,52,53,54,55,56,57] = 0x29b1 := by decide

end Norito.Crc16
