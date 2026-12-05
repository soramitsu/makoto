import MakotoPkg.Defs
import Makoto.Proof.Word
import Makoto.Proof.Seq
import Makoto.Crc64Fold
import Lean

/-! Bind the serial recurrence used by the instruction proofs to Ukehi's
regenerated frame::checksum, including both complements and arbitrary spans. -/
namespace Norito.Crc64Contract
open Makoto.Crc64 Makoto.Crc64Fold MakotoPkg.m_frame

abbrev Byte := BitVec 8
def val {n : Nat} (x : BitVec n) : Int := x.toNat
def bytes (xs : List Byte) := xs.map val

private def nibbles : List Int :=
  [0, 9051005139383707209, 18102010278767414418, 9704381199536204507,
   7257036000092981153, 1814259000023245288, 11493583972846619443, 16292555063049989498,
   14514072000185962306, 13040162471224305931, 3628518000046490576, 5746791986423309721,
   12527462061959317731, 15006518869663149738, 6263731030979658865, 3131865515489829432]

private theorem table : ∀ i : Fin 16,
    Makoto.Seq.get nibbles i.val = val (advance 4 (BitVec.ofNat 64 i.val)) := by decide +kernel

private def nibble (w : Word) := (w >>> (4 : Nat)) ^^^ advance 4 (w &&& 15)

private theorem nibble_linear (a b : Word) : nibble (a ^^^ b) = nibble a ^^^ nibble b := by
  have mask : (a ^^^ b) &&& 15 = (a &&& 15) ^^^ (b &&& 15) := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> cases (15 : Word)[i] <;> rfl
  unfold nibble
  rw [BitVec.ushiftRight_xor_distrib, mask, advance_xor]
  ac_rfl

private theorem nibble_eq (w : Word) : nibble w = advance 4 w :=
  linear_ext _ _ nibble_linear (advance_xor 4) (by decide +kernel) w

private theorem w_xor (a b : Word) :
    Makoto.bxor 64 false (val a) (val b) = val (a ^^^ b) := by
  change val (BitVec.ofInt 64 (Makoto.ofBits false a) ^^^ BitVec.ofInt 64 (Makoto.ofBits false b)) = _
  rw [Makoto.Word.ofInt_ofBits, Makoto.Word.ofInt_ofBits]

private theorem w_not (a : Word) : 18446744073709551615 - val a = val (~~~a) :=
  (Makoto.Word.ofBits_not_unsigned a).symm

private theorem generated_nibble (w : Word) : sf_nibble (val w) = val (advance 4 w) := by
  let idx := w &&& 15
  have bound : idx.toNat < 16 := by
    change (w &&& 15).toNat < 16
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have look := table ⟨idx.toNat,bound⟩
  have proj : BitVec.ofNat 64 idx.toNat = idx := by simp
  rw [proj] at look
  have mask : Makoto.band 64 false (val w) 15 = val idx := by
    change val (BitVec.ofInt 64 (Makoto.ofBits false w) &&& 15) = val (w &&& 15)
    rw [Makoto.Word.ofInt_ofBits]
  have shift : val w / 16 = val (w >>> (4 : Nat)) := by
    simp only [val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.natCast_ediv]
    rfl
  rw [sf_nibble]
  change Makoto.bxor 64 false (val w / 16) (Makoto.Seq.get nibbles (Makoto.band 64 false (val w) 15)) = _
  rw [mask, shift, show val idx = (idx.toNat : Int) by rfl, look, w_xor]
  exact congrArg val (nibble_eq w)

theorem step_correct (prev : Word) (b : Byte) :
    sf_step (val (~~~prev)) (val b) = val (~~~(byteUpdate prev b)) := by
  rw [sf_step, w_not, BitVec.not_not]
  have widen : val b = val (b.setWidth 64) := by
    have fit := b.isLt
    change b.toNat < 256 at fit
    simp [val]
    omega
  rw [widen, w_xor, generated_nibble, generated_nibble, w_not]
  have twice := advance_add 4 4 (prev ^^^ b.setWidth 64)
  exact congrArg (fun w : Word => val (~~~w)) twice.symm

private theorem allBytes (xs : List Byte) :
    ∀ j : Int, 0 ≤ j → j < Makoto.Seq.len (bytes xs) →
      0 ≤ Makoto.Seq.get (bytes xs) j ∧ Makoto.Seq.get (bytes xs) j ≤ 255 := by
  intro j nonneg inRange
  have fit : j.toNat < xs.length := by
    simp [Makoto.Seq.len, bytes] at inRange
    omega
  have small := xs[j.toNat].isLt
  change xs[j.toNat].toNat < 256 at small
  simp [Makoto.Seq.get, bytes, val, List.getD_eq_getElem?_getD, fit, nonneg]
  omega

/-- All spans, including empty spans and spans inside larger backing data. -/
theorem checksum_correct (pre xs suffix : List Byte) :
    sf_checksum (bytes (pre ++ xs ++ suffix)) pre.length (pre.length + xs.length : Nat) =
      val (~~~(xs.foldl byteUpdate (~~~(0 : Word)))) := by
  suffices all : ∀ (rev tail : List Byte),
      sf_checksum (bytes (pre ++ rev.reverse ++ tail)) pre.length (pre.length + rev.reverse.length : Nat) =
        val (~~~(rev.reverse.foldl byteUpdate (~~~(0 : Word)))) by
    simpa using all xs.reverse suffix
  intro rev
  induction rev with
  | nil =>
    intro suffix
    simp only [List.reverse_nil]
    rw [sf_checksum.eq_def]
    simp [bytes, Makoto.Seq.len, val]
  | cons b rev ih =>
    intro suffix
    simp only [List.reverse_cons]
    let xs := rev.reverse
    let data := pre ++ (xs ++ [b]) ++ suffix
    let stop := pre.length + (xs.length+1)
    have len : Makoto.Seq.len (bytes data) = (data.length : Int) := by simp [bytes, Makoto.Seq.len]
    have span : (0 : Int) ≤ pre.length ∧ (pre.length : Int) ≤ stop ∧ (stop : Int) ≤ Makoto.Seq.len (bytes data) := by
      rw [len]
      dsimp [data, stop]
      simp
      omega
    have prev : (stop : Int)-1 = (pre.length + xs.length : Nat) := by dsimp [stop]; omega
    have ne : (stop : Int) ≠ pre.length := by dsimp [stop]; omega
    have last : Makoto.Seq.get (bytes data) ((pre.length + xs.length : Nat) : Int) = val b := by
      have bound : ((pre.length + xs.length : Nat) : Int) < Makoto.Seq.len (bytes data) := by
        rw [len]; dsimp [data]; simp; omega
      rw [Makoto.Seq.get_eq_getElem _ (by omega) bound]
      have align : data = (pre ++ xs) ++ (b :: suffix) := by simp [data, List.append_assoc]
      have atEnd : ((pre.length : Int) + (xs.length : Int)).toNat = pre.length + xs.length := by omega
      simp [bytes, align, atEnd]
    simp only [List.length_append, List.length_singleton]
    change sf_checksum (bytes data) pre.length stop = _
    rw [sf_checksum.eq_def, dif_pos ⟨allBytes data,span⟩, dif_neg ne, prev, last]
    have before := ih (b :: suffix)
    have align : data = pre ++ xs ++ (b :: suffix) := by simp [data, List.append_assoc]
    rw [align, before, step_correct]
    simp
open Lean in
run_cmd do
  for dep in ← collectAxioms ``checksum_correct do
    unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
      throwError "checksum_correct depends on disallowed assumption {dep}"

end Norito.Crc64Contract
