import ConditionObserved

/-! Check both complete decision programs on all four-bit inputs.
The comparison requires a successful Boolean result from each one. -/
namespace NiuePay.Condition
set_option maxRecDepth 65536
set_option maxHeartbeats 300000000
set_option autoImplicit false

theorem source : ∀ f d : Fin 16, execute sail f.val d.val = some (model f.val d.val) := by
  decide +kernel

theorem compiled : ∀ f d : Fin 16, execute generated f.val d.val = some (model f.val d.val) := by
  decide +kernel

theorem agreement {f d : Nat} (hf : f < 16) (hd : d < 16) :
    execute sail f d = some (model f d) ∧ execute generated f d = some (model f d) :=
  ⟨source ⟨f,hf⟩ ⟨d,hd⟩,compiled ⟨f,hf⟩ ⟨d,hd⟩⟩

#print axioms source
#print axioms compiled
#print axioms agreement
end NiuePay.Condition
