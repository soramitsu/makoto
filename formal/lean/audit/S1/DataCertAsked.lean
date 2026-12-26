import DataCertSteps
import DataGoalInstance

/-! The obligations of the instance and the goals of Ukehi. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Steps
open Schema NativeProof
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false

variable [Meaning]

@[cbv_eval] theorem parse0 : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] theorem parse1 : "1".toInt? = some 1 := Int.toInt?_repr 1
@[cbv_eval] theorem parse2 : "2".toInt? = some 2 := Int.toInt?_repr 2
@[cbv_eval] theorem parse1000 : "1000".toInt? = some 1000 := Int.toInt?_repr 1000

theorem accepted : Static.accepts program = true := by cbv

def twice : Func := (program.fns[5]?).getD Example.main
def code : Block := twice.body.getD []

/-- The generator of the Lean model gives the goals that Ukehi gives, in the
    same order and with the same numbers for the variables. -/
theorem asked : ∃ gs, goals program twice = some gs ∧
    gs.map (question (·+3) (fun _ => true) 32) = items.map fun x => some x.question := by
  obtain ⟨gs,made⟩ : ∃ gs, goals program twice = some gs := Option.isSome_iff_exists.mp (by cbv)
  refine ⟨gs,made,?_⟩
  cbv at made
  cases made
  evaluate

#print axioms asked
end Makoto.S1.Raw.Full.Goal.Cert.Steps
