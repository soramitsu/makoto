import MakotoPkg.Defs
import Makoto.Proof.Word
import audit.Norito.Crc16Fold

/-! Link the optimized arithmetic to the recursive definitions that Ukehi
generates from the actual Norito package, with the byte domain made explicit. -/
namespace Norito.Crc16.Contract
open MakotoPkg.m_literal
open Norito.Crc16

def value {n : Nat} (b : BitVec n) : Int := b.toNat

private theorem bits_value (s : Word) (n : Nat) :
    sf_bits (value s) n = value (advance n s) := by
  have domain : 0 ≤ value s ∧ value s ≤ 65535 := by
    have := s.isLt
    change s.toNat < 65536 at this
    unfold value
    omega
  induction n with
  | zero => rw [sf_bits.eq_def]; simp [domain, advance]
  | succ n ih =>
    rw [sf_bits.eq_def, dif_pos ⟨domain, by omega⟩, dif_neg (by omega)]
    have pred : (↑(n+1) - 1 : Int) = n := by omega
    simp only [pred, ih, advance]
    generalize advance n s = t
    have shift : (value t * 2) % 65536 = value (t <<< (1 : Nat)) :=
      (Makoto.Word.shl_wrap t 1).symm
    have mask : Makoto.band 16 false (value t) 32768 =
        value (if t.getLsbD 15 then (0x8000 : Word) else 0) := by
      change value (BitVec.ofInt 16 (Makoto.ofBits false t) &&& BitVec.twoPow 16 15) = _
      rw [Makoto.Word.ofInt_ofBits, BitVec.and_twoPow]
      rfl
    simp only [shift, mask, bitStep]
    have xor (x : Word) : Makoto.bxor 16 false (value x) 4129 = value (x ^^^ 0x1021) := by
      change value (BitVec.ofInt 16 (Makoto.ofBits false x) ^^^ BitVec.ofInt 16 4129) = _
      rw [Makoto.Word.ofInt_ofBits]
      rfl
    cases t.getLsbD 15 <;> simp only [Bool.false_eq_true, if_false, if_true]
    · simp [value]
    · simpa only [show value (0x8000 : Word) ≠ 0 by decide, dite_true] using xor (t <<< (1 : Nat))

private def bytes (bs : List Byte) : List Int := bs.map value

private theorem domain (bs : List Byte) (i : Int) (h : 0 ≤ i) (hn : i < Makoto.Seq.len (bytes bs)) :
    0 ≤ Makoto.Seq.get (bytes bs) i ∧ Makoto.Seq.get (bytes bs) i ≤ 255 := by
  simp [bytes, Makoto.Seq.len] at hn
  have lt : i.toNat < bs.length := by omega
  have b := bs[i.toNat].isLt
  change bs[i.toNat].toNat < 256 at b
  simp [Makoto.Seq.get, h, bytes, List.getD_eq_getElem?_getD, lt, value]
  omega

private theorem crc_empty : sf_crc (bytes []) = 0xffff := by
  rw [sf_crc.eq_def, dif_pos (domain [])]
  rfl

private theorem append_byte (xs : List Byte) (b : Byte) (s : Word)
    (h : sf_crc (bytes xs) = value s) :
    sf_crc (bytes (xs ++ [b])) = value (byteStep s b) := by
  rw [sf_crc.eq_def, dif_pos (domain _)]
  have len : Makoto.Seq.len (bytes (xs ++ [b])) = (xs.length : Int) + 1 := by
    simp [bytes, Makoto.Seq.len]
  simp only [len, show (↑xs.length + 1 : Int) ≠ 0 by omega,
    show (↑xs.length + 1 - 1 : Int) = xs.length by omega]
  have sub : Makoto.Seq.subrange (bytes (xs ++ [b])) 0 xs.length = bytes xs := by
    simp [Makoto.Seq.subrange, bytes]
  have last : Makoto.Seq.get (bytes (xs ++ [b])) xs.length = value b := by
    simp [Makoto.Seq.get, bytes, List.getD_eq_getElem?_getD]
  rw [sub, last, h]
  have hi : value b * 256 = value (high b) := by
    have bound := b.isLt
    change b.toNat < 256 at bound
    simp [high, value, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hi]
  change sf_bits (value (BitVec.ofInt 16 (Makoto.ofBits false s) ^^^ BitVec.ofInt 16 (Makoto.ofBits false (high b)))) 8 = _
  rw [Makoto.Word.ofInt_ofBits, Makoto.Word.ofInt_ofBits]
  exact bits_value _ 8

/-- The real generated Norito contract on every sequence of unsigned bytes. -/
theorem checksum_correct (bs : List Byte) :
    sf_crc (bs.map value) = value (bs.foldl byteStep 0xffff) := by
  suffices ∀ xs : List Byte, sf_crc (bytes xs.reverse) = value (xs.reverse.foldl byteStep 0xffff) by
    simpa [bytes] using this bs.reverse
  intro xs
  induction xs with
  | nil => exact crc_empty
  | cons b xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact append_byte _ _ _ ih

/-- The Rust iterator feeds the tag, the literal colon, and the body in this order. -/
theorem literal_checksum (tag body : List Byte) :
    sf_crc ((tag ++ [58] ++ body).map value) =
      value (body.foldl byteStep (byteStep (tag.foldl byteStep 0xffff) 58)) := by
  simp only [checksum_correct, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem portable_contract (bs : List Byte) :
    value (sliced 0xffff bs) = sf_crc (bs.map value) := by rw [sliced_correct, checksum_correct]

theorem hardware_contract (first : Fold.Block) (rest : List Fold.Block) (tail : List Byte) :
    let last := rest.foldl (fun a b => Fold.fold a ^^^ b) (first ^^^ Fold.seed)
    value (sliced (sliced 0 (Fold.wire 16 last)) tail) =
      sf_crc ((Fold.wire 16 first ++ rest.flatMap (Fold.wire 16) ++ tail).map value) := by
  rw [checksum_correct]
  exact congrArg value (Fold.hardware_correct _ _ _)

end Norito.Crc16.Contract
