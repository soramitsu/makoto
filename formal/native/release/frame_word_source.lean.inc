import FrameWordRange
import HeaderWriterModel
import HeaderSource
import HeaderStoreWordBits
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Norito.Release.FrameWordSource
open Norito.Release.HeaderContract Norito.Release.HeaderWriter MakotoPkg.m_frame MakotoPkg.m_payload
SIGNED_CLAUSES

SIGNED_BODY

theorem effect (off j : Nat) (size : BitVec 64) (old : Byte) :
    coreByte off size j old = (if off ≤ j ∧ j < off+8 then (size >>> ((j-off)*8)).setWidth 8 else old) := by
  simp [coreByte,loop_effect]

def output (xs : List Byte) (off : Nat) (n : BitVec 64) : List Byte :=
  List.ofFn fun (i : Fin xs.length) => coreByte off n i.val (atByte xs i.val)

theorem outputAt (xs : List Byte) (off : Nat) (n : BitVec 64) (i : Nat) (fit : i < xs.length) :
    atByte (output xs off n) i = coreByte off n i (atByte xs i) := by
  simp [output,atByte,List.getD_eq_getElem?_getD,fit]

private theorem window (cap off j : BitVec 64) (fit : off.toNat + 8 ≤ cap.toNat) :
    j-off < (8 : BitVec 64) ↔ off.toNat ≤ j.toNat ∧ j.toNat < off.toNat+8 := by
  have lim := cap.isLt
  by_cases le : off ≤ j
  · change (j-off).toNat < 8 ↔ _; rw [BitVec.toNat_sub_of_le le]; change off.toNat ≤ j.toNat at le; omega
  · change (j-off).toNat < 8 ↔ _; rw [BitVec.toNat_sub]; change ¬ off.toNat ≤ j.toNat at le
    have bound := off.isLt
    have b := j.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem linkedByte (cap off j n : BitVec 64) (old : Byte) (fit : off.toNat + 8 ≤ cap.toNat) :
    (FrameWordRange.run cap off n j old).1 = true ∧
    (FrameWordRange.run cap off n j old).2 = coreByte off.toNat n j.toNat old := by
  have le : off ≤ cap := show off.toNat ≤ cap.toNat by omega
  have left : (8 : BitVec 64) ≤ cap-off := by
    change 8 ≤ (cap-off).toNat;rw [BitVec.toNat_sub_of_le le];omega
  obtain ⟨ok,out⟩ := Bool.and_eq_true_iff.mp (FrameWordRange.normal cap off n j old le left)
  simp only [beq_iff_eq,window cap off j fit] at out
  rw [out,effect]
  refine ⟨ok,?_⟩
  split
  next h =>
    have lo : off ≤ j := h.1
    rw [BitVec.ushiftRight_eq',BitVec.toNat_mul,BitVec.toNat_sub_of_le lo]
    congr 2
    change ((j.toNat-off.toNat)*8)%18446744073709551616 = _
    omega
  next => rfl

private theorem assembled (f : Nat → Byte) (o : Nat) (n : BitVec 64)
    (parts : ∀ j < 8, f (o+j) = (n >>> (j*8)).setWidth 8) : word f o 8 = n := by
  let g := fun i => f (o+(i-23))
  have moved (k : Nat) : word f o k = word g 23 k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [word,ih,g]
  rw [moved]
  apply HeaderStoreWordBits.assembled
  intro j hj
  simpa [g] using parts j hj

theorem signedPost (xs : List Byte) (off : Nat) (n : BitVec 64) (fit : off+8 ≤ xs.length) :
    wordPost (asSource xs) (asSource (output xs off n)) off n.toNat := by
  let after := output xs off n
  have len : after.length = xs.length := by simp [after,output]
  have lens (x : List Byte) : Makoto.Seq.len (asSource x) = (x.length : Int) := by simp [asSource,Makoto.Seq.len]
  have read (j : Nat) (h : j < xs.length) : atByte after j = _ := outputAt xs off n j h
  have parts (j : Nat) (hj : j < 8) : atByte after (off+j) = (n >>> (j*8)).setWidth 8 := by
    rw [read _ (by omega),effect,if_pos (by omega),Nat.add_sub_cancel_left]
  refine ⟨?_,?_,?_⟩
  · unfold sf_wrote
    rw [lens,lens,len]
    refine ⟨⟨⟨by omega,by omega,by omega⟩,rfl⟩,?_⟩
    intro i ⟨lo,hi⟩ away
    rw [← Int.toNat_of_nonneg lo,atByte_source,atByte_source,read _ (by omega),effect,if_neg (by omega)]
  · have dec := word_source after off 8 (by decide) (by omega)
    change sf_word (asSource after) off (8 : Int) = _ at dec ⊢
    rw [dec,assembled _ _ _ parts]
  · intro i ⟨lo,hi⟩
    rw [← Int.toNat_of_nonneg lo, show (off : Int)+i.toNat = ((off+i.toNat : Nat) : Int) by omega,atByte_source,parts _ (by omega)]
    have exponent : (max i 0 * 8).toNat = i.toNat*8 := by omega
    simp [exponent,Makoto.pow2,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow]

theorem verified (xs : List Byte) (cap off n : BitVec 64) (abi : xs.length = cap.toNat) (fit : off.toNat+8 ≤ xs.length) :
    ∃ after : List Byte, wordPost (asSource xs) (asSource after) off.toNat n.toNat ∧
      ∀ (j : BitVec 64) (old : Byte), (j.toNat < xs.length → old = atByte xs j.toNat) →
        (FrameWordRange.run cap off n j old).1 = true ∧
        (FrameWordRange.run cap off n j old).2 = (if j.toNat < xs.length then atByte after j.toNat else old) := by
  refine ⟨_,signedPost xs off.toNat n fit,?_⟩
  intro j old before
  obtain ⟨ok,byte⟩ := linkedByte cap off j n old (abi ▸ fit)
  refine ⟨ok,?_⟩
  rw [byte]
  by_cases inside : j.toNat < xs.length
  · rw [if_pos inside,outputAt _ _ _ _ inside,before inside]
  · rw [if_neg inside,effect,if_neg (by omega)]
end Norito.Release.FrameWordSource
open Lean in
run_cmd do
  let mut allowed := #[`propext, `Classical.choice, `Quot.sound]
  for dep in #[`FrameWordRange.normal, `HeaderStoreWordBits.assembled] do
    for ax in ← collectAxioms dep do allowed := allowed.push ax
  for ax in ← collectAxioms `Norito.Release.FrameWordSource.verified do
    unless allowed.contains ax do throwError "unexpected word-store dependency {ax}"
