import audit.Norito.Crc16
import Makoto.Crc64Fold

/-! The SIMD input lane is a 128-bit polynomial with the most significant
wire byte first. Carry-less products produce the full 128-bit product. -/
namespace Norito.Crc16.Fold
open Norito.Crc16
open Makoto.Crc64Fold (clmul clmul_basis clmul_xor linear_ext lo hi)

abbrev Lane := BitVec 64
abbrev Block := BitVec 128

/-- Read the low n wire bytes of a polynomial, most significant byte first. -/
def wire : Nat → Block → List Byte
  | 0, _ => []
  | n+1, x => wire n (x >>> (8 : Nat)) ++ [x.setWidth 8]

private def read : Nat → Block → Word
  | 0, _ => 0
  | n+1, x => byteStep (read n (x >>> (8 : Nat))) (x.setWidth 8)

/-- Remainder of sixteen wire bytes from initial value zero. -/
def residue (x : Block) : Word := read 16 x

private theorem wire_length (n : Nat) (x : Block) : (wire n x).length = n := by
  induction n generalizing x <;> simp_all [wire]

private theorem wire_read (n : Nat) (x : Block) : (wire n x).foldl byteStep 0 = read n x := by
  induction n generalizing x <;> simp_all [wire, read]

private theorem byteStep_xor (s t : Word) (a b : Byte) :
    byteStep (s ^^^ t) (a ^^^ b) = byteStep s a ^^^ byteStep t b := by
  simp only [byteStep, high, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib, advance_xor]
  ac_rfl

private theorem read_xor (n : Nat) (x y : Block) :
    read n (x ^^^ y) = read n x ^^^ read n y := by
  induction n generalizing x y with
  | zero => simp [read]
  | succ n ih =>
    simp only [read, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor, ih, byteStep_xor]

private theorem advance_add (a b : Nat) (s : Word) :
    advance (a + b) s = advance b (advance a s) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg bitStep ih

private theorem read_initial (n : Nat) (x : Block) (s : Word) :
    (wire n x).foldl byteStep s = advance (8*n) s ^^^ read n x := by
  induction n generalizing x with
  | zero => simp [wire, advance, read]
  | succ n ih =>
    simp only [wire, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, read]
    rw [Nat.mul_succ, advance_add]
    simp only [byteStep, advance_xor]
    ac_rfl

/-- The two full-width products emitted for PMULL or PCLMULQDQ. -/
def fold (x : Block) : Block := clmul (lo x) 0xaefc ^^^ clmul (hi x) 0x650b

-- The 64 basis cases for each lane use the shifted multiplier directly.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem low_basis : ∀ i : Fin 64,
    residue ((0xaefc : Block) <<< i.val) =
      advance 128 (residue ((BitVec.twoPow 64 i).setWidth 128)) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem high_basis : ∀ i : Fin 64,
    residue ((0x650b : Block) <<< i.val) =
      advance 128 (residue ((BitVec.twoPow 64 i).setWidth 128 <<< (64 : Nat))) := by decide +kernel

private theorem low_fold (l : Lane) :
    residue (clmul l 0xaefc) = advance 128 (residue (l.setWidth 128)) := by
  apply linear_ext _ _ _ _ _ l
  · intro a b
    rw [clmul_xor]
    exact read_xor _ _ _
  · intro a b
    simp only [BitVec.setWidth_xor, residue, read_xor, advance_xor]
  · intro i
    rw [clmul_basis]
    exact low_basis i

private theorem high_fold (h : Lane) :
    residue (clmul h 0x650b) = advance 128 (residue (h.setWidth 128 <<< (64 : Nat))) := by
  apply linear_ext _ _ _ _ _ h
  · intro a b
    rw [clmul_xor]
    exact read_xor _ _ _
  · intro a b
    simp only [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib, residue, read_xor, advance_xor]
  · intro i
    rw [clmul_basis]
    exact high_basis i

private theorem split (x : Block) :
    (lo x).setWidth 128 ^^^ ((hi x).setWidth 128 <<< (64 : Nat)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  by_cases h : i < 64
  · simp [lo, hi, hi', h]
  · have sub : i - 64 < 64 := by omega
    have eq : 64 + (i - 64) = i := by omega
    simp [lo, hi, hi', h, sub, eq]

theorem fold_correct (x : Block) : residue (fold x) = advance 128 (residue x) := by
  have linear := read_xor 16
  change (∀ x y, residue (x ^^^ y) = residue x ^^^ residue y) at linear
  rw [fold, linear, low_fold, high_fold, ← advance_xor, ← linear, split]

/-- Folding the accumulator and XORing the next block consumes exactly its
sixteen wire bytes from the current CRC remainder. -/
theorem step_correct (x y : Block) :
    residue (fold x ^^^ y) = (wire 16 y).foldl byteStep (residue x) := by
  rw [read_initial]
  calc
    residue (fold x ^^^ y) = residue (fold x) ^^^ residue y := read_xor 16 _ _
    _ = _ := by rw [fold_correct]; rfl

def seed : Block := 0xffff0000000000000000000000000000

set_option maxRecDepth 8192 in
private theorem seed_value : residue seed = advance 128 0xffff := by decide +kernel

private theorem start_correct (x : Block) :
    residue (x ^^^ seed) = (wire 16 x).foldl byteStep 0xffff := by
  rw [read_initial]
  calc
    residue (x ^^^ seed) = residue x ^^^ residue seed := read_xor 16 _ _
    _ = _ := by rw [seed_value]; exact BitVec.xor_comm _ _

private theorem blocks_correct (x : Block) (xs : List Block) :
    residue (xs.foldl (fun a b => fold a ^^^ b) x) =
      (xs.flatMap (wire 16)).foldl byteStep (residue x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, step_correct]

/-- The complete kernel, including the injected seed, all 16-byte blocks,
the serialization of the last accumulator, and the scalar tail. -/
theorem hardware_correct (first : Block) (rest : List Block) (tail : List Byte) :
    let last := rest.foldl (fun a b => fold a ^^^ b) (first ^^^ seed)
    sliced (sliced 0 (wire 16 last)) tail =
      (wire 16 first ++ rest.flatMap (wire 16) ++ tail).foldl byteStep 0xffff := by
  simp only [sliced_correct, List.foldl_append]
  rw [wire_read, ← residue, blocks_correct, start_correct]

end Norito.Crc16.Fold
