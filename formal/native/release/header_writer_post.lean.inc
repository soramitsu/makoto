import HeaderWriterModel
import HeaderSource
import FramePrimitiveSource
import HeaderStoreWordBits
set_option linter.unusedSimpArgs false
namespace Norito.Release.HeaderWriter
open Norito.Release.HeaderContract MakotoPkg.m_frame MakotoPkg.m_payload

def tag : T_Layout → Nat
  | .v_Fixed => 0 | .v_Compact => 1 | .v_Dense => 2

def output (xs ys : List Byte) (l : T_Layout) (start : Nat) (size : BitVec 64) : List Byte :=
  List.ofFn fun (i : Fin xs.length) => coreByte (tag l) start size (atByte ys) i.val (atByte xs i.val)

@[simp] theorem output_length (xs ys : List Byte) (l : T_Layout) (s : Nat) (n : BitVec 64) :
    (output xs ys l s n).length = xs.length := by simp [output]

theorem output_at (xs ys : List Byte) (l : T_Layout) (s : Nat) (n : BitVec 64) (i : Nat)
    (ok : 40 ≤ s) (hi : i < xs.length) : atByte (output xs ys l s n) i = wire (tag l) s n (atByte ys) i (atByte xs i) := by
  have h : atByte (output xs ys l s n) i = coreByte (tag l) s n (atByte ys) i (atByte xs i) := by
    simp [atByte,output,List.getD_eq_getElem?_getD,hi]
  exact h.trans (source_effect _ _ _ _ _ _ ok)

theorem sourcePost (xs ys : List Byte) (l : T_Layout) (s : Nat) (n : BitVec 64)
    (hs : 40 ≤ s ∧ s ≤ xs.length) (len : ys.length = 16) (limit : n.toNat ≤ 67108864) (cap : xs.length < 2^64) :
    let a := output xs ys l s n
    sf_metadata (asSource a) (asSource ys) ∧ sf_declared (asSource a) = l ∧
    sf_word (asSource a) 23 8 = (n.toNat : Int) ∧ sf_padded (asSource a) s ∧
    (∀ j < 8, atByte a (23+j) = (n >>> (j*8)).setWidth 8) ∧
    sf_wrote (asSource xs) (asSource a) 0 s := by
  let a := output xs ys l s n
  have al : a.length = xs.length := output_length ..
  have read (j : Nat) (h : j < xs.length) : atByte a j = wire (tag l) s n (atByte ys) j (atByte xs j) := output_at _ _ _ _ _ _ hs.1 h
  have siz (j : Nat) (hj : j < 8) : atByte a (23+j) = (n >>> (j*8)).setWidth 8 := by
    rw [read _ (by omega)]; unfold wire
    simp only [if_neg (show ¬ (40 ≤ 23+j ∧ 23+j < s) by omega), if_neg (show 23+j ≠ 39 by omega),
      if_pos (show 23 ≤ 23+j ∧ 23+j < 31 by omega),Nat.add_sub_cancel_left]
  have decoded : sf_word (asSource a) 23 8 = (n.toNat : Int) := by
    have b := word_source a 23 8 (by decide) (by omega)
    change sf_word (asSource a) 23 8 = _ at b
    rw [b, HeaderStoreWordBits.assembled n (atByte a) siz]
  have atS (j : Nat) (h : j < 16) : atByte a (6+j) = atByte ys j := by
    rw [read _ (by omega)]; unfold wire
    simp only [if_neg (show ¬ (40 ≤ 6+j ∧ 6+j < s) by omega), if_neg (show 6+j ≠ 39 by omega),
      if_neg (show ¬ (23 ≤ 6+j ∧ 6+j < 31) by omega), if_neg (show 6+j ≠ 22 by omega),
      if_pos (show 6 ≤ 6+j ∧ 6+j < 22 by omega),Nat.add_sub_cancel_left]
  have lens (vs : List Byte) : Makoto.Seq.len (asSource vs) = (vs.length : Int) := by simp [Makoto.Seq.len,asSource]
  have gen := atByte_source a
  GENERATED_READS
  have schema : ∀ i : Int, 0 ≤ i ∧ i < 16 → Makoto.Seq.get (asSource a) (6+i) = Makoto.Seq.get (asSource ys) i := by
    intro i ⟨lo,hi⟩; rw [← Int.toNat_of_nonneg lo, show (6 : Int) + i.toNat = ((6+i.toNat : Nat) : Int) by omega,
      atByte_source,atByte_source,atS _ (by omega)]
  have metadata : sf_metadata (asSource a) (asSource ys) := by
    unfold sf_metadata sf_bounded_metadata sf_magic
    rw [lens,lens,al,len,decoded]; cases l <;> simp_all [tag] <;> omega
  have decl : sf_declared (asSource a) = l := by unfold sf_declared; cases l <;> simp_all [tag]
  have pad : sf_padded (asSource a) s := by
    refine ⟨⟨by omega,by rw [lens,al];omega⟩,?_⟩
    intro i ⟨lo,hi⟩;rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega),atByte_source,read _ (by omega)]
    unfold wire; rw [if_pos (by omega)]; rfl
  have writes : sf_wrote (asSource xs) (asSource a) 0 s := by
    unfold sf_wrote; rw [lens,lens,al]; refine ⟨⟨⟨by omega,by omega,by omega⟩,rfl⟩,?_⟩
    intro i ⟨lo,hi⟩ away;rw [← Int.toNat_of_nonneg lo,atByte_source,atByte_source,read _ (by omega)]
    rw [← source_effect _ _ _ _ _ _ hs.1,retainedChecksumAndSuffix _ _ _ _ _ _ hs.1 (Or.inr (by omega))]
  exact ⟨metadata,decl,decoded,pad,siz,writes⟩
end Norito.Release.HeaderWriter
