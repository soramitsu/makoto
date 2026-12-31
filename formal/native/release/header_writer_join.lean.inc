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

theorem linkedPlain (od sd out schema : BitVec 64) (packed : BitVec 128) (cap reg start n : BitVec 64)
    (xs ys : List Byte) (mem : BitVec 64 → Byte) (l : T_Layout) (capABI : xs.length = cap.toNat) (schemaABI : ys.length = 16)
    (layoutABI : tag l = reg.toNat) (memoryABI : represented xs ys mem out packed)
    (valid : HeaderSlotPlain.domain od sd out schema packed cap reg start n = true) :
    let post := output xs ys l start.toNat n
    signedOutput xs ys post l start.toNat n ∧
    (∀ p, WrittenPlain.observed od sd out schema packed cap reg start n p (mem p) =
      (if (p-out).toNat < xs.length then atByte post (p-out).toNat else mem p)) ∧
    HeaderSlotPlain.guards od sd out schema packed cap reg start n = true ∧ (HeaderSlotPlain.windows od sd out schema packed cap reg start n).all (HeaderSlotPlain.fits out cap) = true := by
  have h := valid
  unfold HeaderSlotPlain.domain at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have lower : (40 : BitVec 64) ≤ start := by grind
  have upper : start ≤ cap := by grind
  have limit : n ≤ (67108864 : BitVec 64) := by grind
  have bounds : 40 ≤ start.toNat ∧ start.toNat ≤ xs.length := ⟨lower,by rw [capABI]; exact upper⟩
  refine ⟨sourcePost xs ys l start.toNat n bounds schemaABI limit (capABI ▸ cap.isLt),?_,HeaderSlotPlain.checked od sd out schema packed cap reg start n valid⟩
  intro p
  rw [(WrittenPlain.joined od sd out schema packed cap reg start n p (mem p) valid).1]
  by_cases inside : (p-out).toNat < xs.length
  · rw [if_pos inside, output_at _ _ _ _ _ _ lower inside, source_effect _ _ _ _ _ _ lower,
      memoryABI.1 p inside,layoutABI,schemaCongr _ _ memoryABI.2]
  · rw [if_neg inside,retainedChecksumAndSuffix _ _ _ _ _ _ lower (Or.inr (by omega))]

theorem linkedPadded (od sd out schema : BitVec 64) (packed : BitVec 128) (cap reg start n : BitVec 64)
    (xs ys : List Byte) (mem : BitVec 64 → Byte) (l : T_Layout) (capABI : xs.length = cap.toNat) (schemaABI : ys.length = 16)
    (layoutABI : tag l = reg.toNat) (memoryABI : represented xs ys mem out packed)
    (valid : HeaderSlotPadded.domain od sd out schema packed cap reg start n = true) :
    let post := output xs ys l start.toNat n
    signedOutput xs ys post l start.toNat n ∧
    (∀ p, WrittenPadded.observed od sd out schema packed cap reg start n p (mem p) =
      (if (p-out).toNat < xs.length then atByte post (p-out).toNat else mem p)) ∧
    HeaderSlotPadded.guards od sd out schema packed cap reg start n = true ∧ (HeaderSlotPadded.windows od sd out schema packed cap reg start n).all (HeaderSlotPadded.fits out cap) = true := by
  have h := valid
  unfold HeaderSlotPadded.domain at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have lower : (40 : BitVec 64) ≤ start := by grind
  have upper : start ≤ cap := by grind
  have limit : n ≤ (67108864 : BitVec 64) := by grind
  have bounds : 40 ≤ start.toNat ∧ start.toNat ≤ xs.length := ⟨lower,by rw [capABI]; exact upper⟩
  refine ⟨sourcePost xs ys l start.toNat n bounds schemaABI limit (capABI ▸ cap.isLt),?_,HeaderSlotPadded.checked od sd out schema packed cap reg start n valid⟩
  intro p
  rw [(WrittenPadded.joined od sd out schema packed cap reg start n p (mem p) valid).1]
  by_cases inside : (p-out).toNat < xs.length
  · rw [if_pos inside, output_at _ _ _ _ _ _ lower inside, source_effect _ _ _ _ _ _ lower,
      memoryABI.1 p inside,layoutABI,schemaCongr _ _ memoryABI.2]
  · rw [if_neg inside,retainedChecksumAndSuffix _ _ _ _ _ _ lower (Or.inr (by omega))]
end Norito.Release.HeaderWriter
