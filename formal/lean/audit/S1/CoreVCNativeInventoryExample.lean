import CoreVCNativeInventory
import CoreVCNativeExample

/-! Reuse the observed release proof. The proofs of the controls do
not inspect the arithmetic witnesses a second time. -/
namespace Makoto.S1.CoreVC.Native.Example
open Bridge Calls Calls.Sample Windows NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000

theorem inventory :
    observed.goals.length = receipts.length ∧ (receipts.map Receipt.bytes).Nodup ∧
      (receipts.map Receipt.bytes).mapM identityOf = some (sequenceOf base observed.goals receipts) :=
  ledger (Calls.accepted_iff.mp matched).2 checked_all

/-- Neither the second payload nor a second copy of the first one can
stand in for the other precondition, for any remaining suffix. -/
theorem swapped (tail : List Receipt) :
    ¬ Each (Certified kernel base) observed.goals (Goal1.receipt :: Goal0.receipt :: tail) := by
  intro wrong
  have first : Certified kernel base Goal0.goal Goal1.receipt := position wrong 0 rfl rfl
  have impossible : Goal0.goal.id ≠ Goal1.goal.id := by decide +kernel
  exact impossible (reused first Goal1.certified rfl).1

theorem duplicated (tail : List Receipt) :
    ¬ Each (Certified kernel base) observed.goals (Goal0.receipt :: Goal0.receipt :: tail) := by
  intro wrong
  have ok := (ledger (Calls.accepted_iff.mp matched).2 wrong).2.1
  simp at ok

theorem changedBase (other : Bytes) (bad : other ≠ base) :
    ¬ Each (Certified kernel other) observed.goals receipts := by
  intro wrong
  have first : Certified kernel other Goal0.goal Goal0.receipt := position wrong 0 rfl rfl
  exact bad (reused first Goal0.certified rfl).2.1

#print axioms inventory
#print axioms swapped
#print axioms duplicated
#print axioms changedBase
end Makoto.S1.CoreVC.Native.Example
