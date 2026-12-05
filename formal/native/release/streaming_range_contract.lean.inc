import audit.Norito.Crc64Contract
import StreamingRange
namespace Norito.Release.StreamingRange.Contract
open Makoto.Crc64 Makoto.Crc64Fold MakotoPkg.m_frame Norito.Crc64Contract
private theorem allBytes (xs : List Byte) :
    ∀ j : Int, 0 ≤ j → j < Makoto.Seq.len (Norito.Crc64Contract.bytes xs) →
      0 ≤ Makoto.Seq.get (Norito.Crc64Contract.bytes xs) j ∧ Makoto.Seq.get (Norito.Crc64Contract.bytes xs) j ≤ 255 := by
  intro j nonneg inRange
  have fit : j.toNat < xs.length := by
    simp [Makoto.Seq.len, Norito.Crc64Contract.bytes] at inRange
    omega
  have small := xs[j.toNat].isLt
  change xs[j.toNat].toNat < 256 at small
  simp [Makoto.Seq.get, Norito.Crc64Contract.bytes, val, List.getD_eq_getElem?_getD, fit, nonneg]
  omega

/-- Source `continued` extends the caller’s finalized checksum over exactly the selected bytes. -/
theorem continuedCorrect (seed : Word) (pre xs suffix : List Byte) :
    sf_continued (val seed) (Norito.Crc64Contract.bytes (pre ++ xs ++ suffix)) pre.length (pre.length + xs.length : Nat) =
      val (~~~(xs.foldl byteUpdate (~~~seed))) := by
  have bounds : 0 ≤ val seed ∧ val seed ≤ 18446744073709551615 := by
    have bound := seed.isLt; change seed.toNat < 18446744073709551616 at bound; unfold val; omega
  suffices all : ∀ (rev tail : List Byte),
      sf_continued (val seed) (Norito.Crc64Contract.bytes (pre ++ rev.reverse ++ tail)) pre.length (pre.length + rev.reverse.length : Nat) =
        val (~~~(rev.reverse.foldl byteUpdate (~~~seed))) by
    simpa using all xs.reverse suffix
  intro rev
  induction rev with
  | nil =>
    intro suffix
    simp only [List.reverse_nil, List.append_nil, List.length_nil, Nat.add_zero, List.foldl_nil, BitVec.not_not]
    have sp : (0 : Int) ≤ pre.length ∧ (pre.length : Int) ≤ pre.length ∧
        (pre.length : Int) ≤ Makoto.Seq.len (Norito.Crc64Contract.bytes (pre ++ suffix)) := by
      simp [Norito.Crc64Contract.bytes, Makoto.Seq.len]
      omega
    rw [sf_continued.eq_def, dif_pos ⟨⟨bounds, allBytes (pre ++ suffix)⟩, sp⟩, dif_pos rfl]
  | cons b rev ih =>
    intro suffix
    simp only [List.reverse_cons]
    let xs := rev.reverse
    let data := pre ++ (xs ++ [b]) ++ suffix
    let stop := pre.length + (xs.length+1)
    have len : Makoto.Seq.len (Norito.Crc64Contract.bytes data) = (data.length : Int) := by simp [Norito.Crc64Contract.bytes, Makoto.Seq.len]
    have span : (0 : Int) ≤ pre.length ∧ (pre.length : Int) ≤ stop ∧ (stop : Int) ≤ Makoto.Seq.len (Norito.Crc64Contract.bytes data) := by
      rw [len]
      dsimp [data, stop]
      simp
      omega
    have prev : (stop : Int)-1 = (pre.length + xs.length : Nat) := by dsimp [stop]; omega
    have ne : (stop : Int) ≠ pre.length := by dsimp [stop]; omega
    have last : Makoto.Seq.get (Norito.Crc64Contract.bytes data) ((pre.length + xs.length : Nat) : Int) = val b := by
      have bound : ((pre.length + xs.length : Nat) : Int) < Makoto.Seq.len (Norito.Crc64Contract.bytes data) := by
        rw [len]; dsimp [data]; simp; omega
      rw [Makoto.Seq.get_eq_getElem _ (by omega) bound]
      have align : data = (pre ++ xs) ++ (b :: suffix) := by simp [data, List.append_assoc]
      have atEnd : ((pre.length : Int) + (xs.length : Int)).toNat = pre.length + xs.length := by omega
      simp [Norito.Crc64Contract.bytes, align, atEnd]
    simp only [List.length_append, List.length_singleton]
    change sf_continued (val seed) (Norito.Crc64Contract.bytes data) pre.length stop = _
    rw [sf_continued.eq_def, dif_pos ⟨⟨bounds,allBytes data⟩,span⟩, dif_neg ne, prev, last]
    have before := ih (b :: suffix)
    have align : data = pre ++ xs ++ (b :: suffix) := by simp [data, List.append_assoc]
    rw [align, before, step_correct]
    simp

theorem nativeContinued (m : Mem) (n p : Nat) (pre suffix : List (BitVec 8)) (seed : Word) :
    sf_continued (val seed) (Norito.Crc64Contract.bytes (pre ++ StreamingRange.bytes m n p ++ suffix)) pre.length
      (pre.length+(StreamingRange.bytes m n p).length : Nat) = val (consume m n p seed) := by
  rw [consumeCorrect]; apply continuedCorrect
private theorem byteLength (m : Mem) (n p : Nat) : (StreamingRange.bytes m n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [StreamingRange.bytes, ih]

/-- The returned native registers and exact charge implement the generated
source continuation on successful ranges; invalid ranges return None. -/
theorem linkedSourceContinued (slide : Nat) (m : Mem) (a : Args) (ptr len : Nat)
    (loaded : Loader slide m) (desc : a.descriptor.toNat + 16 ≤ 2^64)
    (data : (m.word a.descriptor.toNat).toNat = ptr)
    (length : (m.word (a.descriptor.toNat + 8)).toNat = len) (fit : ptr + len < 2^64) :
    ∃ r, Run plan m slide a (charge a len) r ∧
      (if a.start.toNat ≤ a.stop.toNat ∧ a.stop.toNat ≤ len then
        r.tag = 1 ∧ ∀ (pre suffix : List Byte), pre.length = a.start.toNat →
          sf_continued (val a.seed)
            (Norito.Crc64Contract.bytes (pre ++ StreamingRange.bytes m (a.stop.toNat - a.start.toNat)
              (ptr + a.start.toNat) ++ suffix)) a.start.toNat a.stop.toNat = val r.value
      else r.tag = 0 ∧ r.value = 0) ∧
      ∀ access ∈ r.reads, Allowed a.descriptor.toNat (ptr+a.start.toNat)
        (ptr+a.stop.toNat) (slide+plan.table) access := by
  obtain ⟨_,r,run,reply,reads⟩ := linkedRange slide m a ptr len loaded desc data length fit
  refine ⟨r,run,?_,reads⟩
  by_cases h : a.start.toNat ≤ a.stop.toNat ∧ a.stop.toNat ≤ len
  · simp only [correctReply, if_pos h] at reply
    simp only [if_pos h]
    refine ⟨reply.1,?_⟩
    intro pre suffix before
    have exact := nativeContinued m (a.stop.toNat-a.start.toNat) (ptr+a.start.toNat) pre suffix a.seed
    rw [byteLength, before, Nat.add_sub_of_le h.1, ← reply.2] at exact
    exact exact
  · simpa only [correctReply,if_neg h] using reply

end Norito.Release.StreamingRange.Contract
open Lean in
run_cmd do
  for a in ← collectAxioms ``Norito.Release.StreamingRange.Contract.linkedSourceContinued do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains a do throwError "unexpected dependency {a}"
#print axioms Norito.Release.StreamingRange.Contract.nativeContinued
#print axioms Norito.Release.StreamingRange.Contract.linkedSourceContinued
