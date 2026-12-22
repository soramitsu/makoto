import SemanticsDecodeStep
import SemanticsDecodeTables

/-! Universal wrapper semantics for the reconstructed ordered decoder.
The call and return laws are required only at real execution targets. -/
namespace NiuePay.SemanticsDecode
open TopControl
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
noncomputable section

variable {α β : Type}

theorem decoded (m : Model α β) (ok : Ready m)
    (isa : String) (pc word : Nat) (before after : Int) (fn : String) (xs : List Nat)
    (hit : Dispatch.decode true isa word before = (after,.call fn xs)) (w : World α) :
    Dispatch.decode false isa word before = (after,.call fn xs) ∧
    ∃ out, ∀ side, body m side isa pc word fn xs {w with see := after} = some out := by
  rw [Dispatch.decode_eq] at hit
  exact ⟨hit,bodies groups m ok isa pc word before after fn xs hit _⟩

theorem wrappers (m : Model α β) (ok : Ready m) (other : Handler α) (depth : Nat) :
    run patched (handlers m other true) depth = run sail (handlers m other false) depth := by
  rw [patched_unrestricted,handlers_eq groups m ok other]

theorem steps (m : Model α β) (ok : Ready m) (other : Handler α) (depth count : Nat) :
    Relation.record (run patched (handlers m other true) depth .step []) count =
    Relation.record (run sail (handlers m other false) depth .step []) count := by
  rw [wrappers m ok other depth]

#print axioms decoded
#print axioms wrappers
#print axioms steps
end
end NiuePay.SemanticsDecode
