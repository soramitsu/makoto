import WrittenPlain
import WrittenPadded
import HeaderWriterPost
import HeaderWriterRefusal
namespace Norito.Release.HeaderWriter
open Norito.Release.HeaderContract MakotoPkg.m_frame MakotoPkg.m_payload

/-- Predicates from the signed postcondition; the fixed-width size field is also decoded. -/
def signedOutput (xs ys a : List Byte) (l : T_Layout) (start : Nat) (n : BitVec 64) : Prop :=
  sf_metadata (asSource a) (asSource ys) ∧ sf_declared (asSource a) = l ∧
  sf_word (asSource a) 23 8 = (n.toNat : Int) ∧ sf_padded (asSource a) start ∧
  (∀ j < 8, atByte a (23+j) = (n >>> (j*8)).setWidth 8) ∧
  sf_wrote (asSource xs) (asSource a) 0 start

/-- Byte reads use the same two disjoint AArch64 slice loans as the native routine. -/
def represented (xs ys : List Byte) (mem : BitVec 64 → Byte) (out : BitVec 64) (schemaBytes : BitVec 128) : Prop :=
  (∀ p : BitVec 64, (p-out).toNat < xs.length → mem p = atByte xs (p-out).toNat) ∧
  (∀ i < 16, atSchema schemaBytes i = atByte ys i)

private theorem schemaCongr (s t : Nat → Byte) (eq : ∀ i < 16, s i = t i)
    (l start : Nat) (n : BitVec 64) (j : Nat) (old : Byte) :
    wire l start n s j old = wire l start n t j old := by
  unfold wire
  by_cases used : 6 ≤ j ∧ j < 22
  · simp only [if_pos used, eq (j-6) (by omega)]
  · simp only [if_neg used]

NATIVE_POST
end Norito.Release.HeaderWriter
