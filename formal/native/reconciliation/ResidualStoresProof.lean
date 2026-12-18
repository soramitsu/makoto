import ResidualStoresCuts

/-!
Each trace must return the same stop as the existing cut and a separate
list of all output stores. A backedge has no such stores. Invalid descriptor
lengths have none either. A valid empty call still executes one of the two
complete publication sequences.
-/
namespace NiuePay.A64.Residual.Stores
open NiuePay.Batch
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
-- Unfold the small interpreter directly. Restrict simplification to
-- distributing map over the reference tree on the right.
set_option smartUnfolding false

theorem entryTrace (n : Lengths) (s : Totals) (count : Word) :
    Begin.entry n s count = (entry n s count).map entryLog := by
  conv => rhs; rw [entryLifted]
  conv => rhs; simp only [Entry.tree, Entry.capacityPath, Entry.fastPath, Entry.slowPath,
    apply_ite (Option.map entryLog)]
  rfl

theorem checkedTrace (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    Slow.checked n s d i r = (Checked.checked n s d i r).map rowLog := by
  conv => rhs; rw [Checked.lifted]
  conv => rhs; simp only [Checked.decision, Checked.transfer, Checked.charge, Checked.commit,
    apply_ite (Option.map rowLog)]
  rfl

theorem regularTrace (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    Fast.regular n s d i r = (Regular.regular n s d i r).map rowLog := by
  conv => rhs; rw [Regular.regularLifted]
  conv => rhs; simp only [Regular.decision, Regular.finish, apply_ite (Option.map rowLog)]
  rfl

#print axioms entryTrace
#print axioms checkedTrace
#print axioms regularTrace
end NiuePay.A64.Residual.Stores
