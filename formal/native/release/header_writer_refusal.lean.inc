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

CALLER_THEOREMS
end Norito.Release.HeaderWriter
