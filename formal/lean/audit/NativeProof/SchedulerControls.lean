import audit.NativeProof.SchedulerControl

namespace NativeProof.Scheduler
open SchedulerSource

theorem parent_order (i : Nat) (ps : List Nat) : visits i ps = i::ps := by rfl
theorem recorded_sign (b : Bool) : polarity b = b := by rfl
theorem conflict_drops (b : Bool) : continues b = b := by rfl
theorem budget_endpoint : ¬ stepLimit maxSteps ∧ stepLimit (maxSteps+1) := by decide
theorem fork_order (one other : α) (rest : List α) : alternatives one other rest = one::other::rest := by rfl
theorem terminal_prefix (xs : List α) (b : α) : appendTerminal xs b = xs++[b] := by rfl

end NativeProof.Scheduler
