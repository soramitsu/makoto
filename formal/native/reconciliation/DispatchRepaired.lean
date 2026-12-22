import DispatchLink
import TopDepth

/-! The separate derived C emission has an exception exit and a T16 PC
update. The two changes affect no dispatch table or body. -/
namespace NiuePay.TopControl
set_option autoImplicit false
variable {α : Type}

theorem repaired_handlers (execute : Execute α) (other : Handler α) (depth : Nat) :
    run corrected (connected execute other true) depth =
      run sail (connected execute other false) depth :=
  corrected_dispatch Dispatch.decode Dispatch.decode_eq (invoke execute) other depth

theorem repaired_step (execute : Execute α) (other : Handler α)
    (finite : Terminating (connected execute other false)) (extra : Nat) (w : World α) :
    Equivalent (run corrected (connected execute other true) 7 .step [] w)
      (run sail (connected execute other false) (7+extra) .step [] w) := by
  rw [repaired_handlers]
  exact seven sail source_ranked _ finite extra .step [] w

#print axioms repaired_handlers
#print axioms repaired_step
end NiuePay.TopControl
