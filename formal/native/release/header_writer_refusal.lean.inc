import SealWriterRefusal
import CopyWriterRefusal
import FramePrimitiveSource
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Norito.Release.HeaderWriter
open Norito.Release.FramePrimitives MakotoPkg.m_frame MakotoPkg.m_payload

private theorem sourceOffset (l : T_Layout) (arg a : BitVec 64) (abi : arg.setWidth 32 = layout l) :
    sf_offset l a.toNat = ((offsetValue (arg.setWidth 32) a).toNat : Int) := by
  have valid : arg.setWidth 32 < (3 : BitVec 32) := by rw [abi]; cases l <;> decide
  obtain ⟨_,out⟩ := Bool.and_eq_true_iff.mp (offsetCorrect arg a valid)
  have linked := (linkedPayloadStart l arg a abi).2
  rw [beq_iff_eq] at out
  rw [← linked,out]

private theorem len16 (v : BitVec 64) : v = 16 ↔ v.toNat = 16 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

theorem sealGuard (l : T_Layout) (arg a cap sch src n : BitVec 64) (abi : arg.setWidth 32 = layout l) :
    SealWriterRefusal.sealOK arg a cap sch src n = true ↔ sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) n.toNat := by
  rw [sourceOffset l arg a abi]
  let s := offsetValue (arg.setWidth 32) a
  change decide (sch = 16 ∧ 40 ≤ s ∧ s ≤ n ∧ n ≤ cap ∧ n-s ≤ 67108864) = true ↔ sf_fits _ _ s.toNat _
  by_cases h : s ≤ n
  · simp only [decide_eq_true_eq,sf_fits,len16,BitVec.le_def,BitVec.toNat_sub_of_le h]
    change (_ ∧ 40 ≤ s.toNat ∧ _ ∧ _ ∧ n.toNat - s.toNat ≤ 67108864) ↔ _
    omega
  · simp only [decide_eq_true_eq,sf_fits,len16,BitVec.le_def]
    change ¬ s.toNat ≤ n.toNat at h; omega

theorem copyGuard (l : T_Layout) (arg a cap sch src n : BitVec 64) (abi : arg.setWidth 32 = layout l) :
    CopyWriterRefusal.writeOK arg a cap sch src n = true ↔
      n.toNat ≤ src.toNat ∧ sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) (sf_offset l a.toNat + n.toNat) := by
  rw [sourceOffset l arg a abi]
  let s := offsetValue (arg.setWidth 32) a
  change decide (n ≤ src ∧ sch = 16 ∧ 40 ≤ s ∧ s ≤ cap ∧ n ≤ cap-s ∧ n ≤ 67108864) = true ↔
    _ ∧ sf_fits _ _ s.toNat ((s.toNat : Int)+n.toNat)
  by_cases h : s ≤ cap
  · simp only [decide_eq_true_eq,sf_fits,len16,BitVec.le_def,BitVec.toNat_sub_of_le h]
    change (_ ∧ _ ∧ 40 ≤ s.toNat ∧ _ ∧ n.toNat ≤ cap.toNat-s.toNat ∧ n.toNat ≤ 67108864) ↔ _
    omega
  · simp only [decide_eq_true_eq,sf_fits,len16,BitVec.le_def]
    change ¬ s.toNat ≤ cap.toNat at h; omega

/-- The traced public writer makes no caller-memory changes before its first effect.
    A refused invocation executes none of them, for every initial state and effect implementation. -/
def applyCalls {α : Type} (hasCalls : Bool) (effects : α → α) (old : α) :=
  if hasCalls then effects old else old

theorem sealResult (l : T_Layout) (arg a cap out schema src sch sl n : BitVec 64)
    (abi : arg.setWidth 32 = layout l) (valid : SealWriterRefusal.valid out schema cap sch arg = true) :
    let r := SealWriterRefusal.observed out cap sch n a arg
    r.1 = true ∧
    ((sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) n.toNat) → r.2.1 = 1 ∧ r.2.2 = true ∧ ((SealWriterRefusal.returned cap sch n a arg).toNat : Int) = (n.toNat : Int)) ∧
    (¬ (sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) n.toNat) → r.2.1 = 0 ∧ r.2.2 = false ∧
      ∀ (α : Type) (effects : α → α) (old : α), applyCalls r.2.2 effects old = old) := by
  have checked := SealWriterRefusal.outcome arg a cap out schema src sch sl n valid
  simp only [Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨covers,tagged⟩,calls⟩,returned⟩ := checked
  have same := sealGuard l arg a cap sch sl n abi
  refine ⟨covers,?_,?_⟩
  · intro accept
    have yes := same.mpr accept
    rw [yes] at tagged calls returned
    refine ⟨tagged,calls,?_⟩
    rw [returned]; simp only [if_true,decide_true]
    CORE_BODY
  · intro reject
    have no : SealWriterRefusal.sealOK arg a cap sch sl n = false := Bool.eq_false_iff.mpr (fun h => reject (same.mp h))
    rw [no] at tagged calls
    exact ⟨tagged,calls,fun α _ _ => by simp only [applyCalls,calls,Bool.false_eq_true,if_false]⟩

theorem copyResult (l : T_Layout) (arg a cap out schema src sch sl n : BitVec 64)
    (abi : arg.setWidth 32 = layout l) (valid : CopyWriterRefusal.valid out schema src cap sch sl arg = true) :
    let r := CopyWriterRefusal.observed out src cap sch sl n a arg
    r.1 = true ∧
    ((n.toNat ≤ sl.toNat ∧ sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) (sf_offset l a.toNat + n.toNat)) → r.2.1 = 1 ∧ r.2.2 = true ∧ ((CopyWriterRefusal.returned out src cap sch sl n a arg).toNat : Int) = sf_offset l a.toNat + n.toNat) ∧
    (¬ (n.toNat ≤ sl.toNat ∧ sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) (sf_offset l a.toNat + n.toNat)) → r.2.1 = 0 ∧ r.2.2 = false ∧
      ∀ (α : Type) (effects : α → α) (old : α), applyCalls r.2.2 effects old = old) := by
  have checked := CopyWriterRefusal.outcome arg a cap out schema src sch sl n valid
  simp only [Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨covers,tagged⟩,calls⟩,returned⟩ := checked
  have same := copyGuard l arg a cap sch sl n abi
  refine ⟨covers,?_,?_⟩
  · intro accept
    have yes := same.mpr accept
    rw [yes] at tagged calls returned
    refine ⟨tagged,calls,?_⟩
    rw [returned]; simp only [if_true,decide_true]
    rw [sourceOffset l arg a abi] at accept ⊢
    unfold sf_fits at accept
    have capLt := cap.isLt
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro reject
    have no : CopyWriterRefusal.writeOK arg a cap sch sl n = false := Bool.eq_false_iff.mpr (fun h => reject (same.mp h))
    rw [no] at tagged calls
    exact ⟨tagged,calls,fun α _ _ => by simp only [applyCalls,calls,Bool.false_eq_true,if_false]⟩
end Norito.Release.HeaderWriter
