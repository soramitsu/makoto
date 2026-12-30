import ValidatorBridgeAdmissionCases
import ValidatorBridgeAdmissionDepth

/-! For a record with an optional boxed successor, runtime depth
    depends on the number of present links. Each actual successor
    consumes the record, option and box levels. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def chain : Nat → Value
  | 0 => .node (.record 0) [.node .none []]
  | n+1 => .node (.record 0) [.node .some [.node (.box n) [chain n]]]

theorem chainDepth {p : Schema.Program} (layout : p.types[0]? = some (.Struct node))
    (n k : Nat) (holes : Bool) : fits p holes k (.Struct 0) (chain n) = decide (3*n + 2 ≤ k) := by
  induction n generalizing k with
  | zero =>
    match k with
    | 0 | 1 => simp [chain,fits,layout,node,nextField]
    | _+2 => simp [chain,fits,layout,node,nextField]
  | succ n ih =>
    match k with
    | 0 | 1 | 2 =>
      simp [chain,fits,layout,node,nextField]
    | k+3 =>
      have arithmetic : (3*n + 2 ≤ k) = (3*(n+1) + 2 ≤ k+3) := propext (by omega)
      simp [chain,fits,layout,node,nextField,ih,arithmetic]

theorem wellFormed {p : Schema.Program} (layout : p.types[0]? = some (.Struct node))
    (n : Nat) : Static.Has p false (.Struct 0) (chain n) :=
  valueDepth.mpr ⟨3*n+2,fun k h => (chainDepth layout n k false).trans (decide_eq_true h)⟩

theorem noUniformDepth (k : Nat) :
    ∃ v, Static.Has recursivePkg false (.Struct 0) v ∧ fits recursivePkg false k (.Struct 0) v = false := by
  refine ⟨chain k,wellFormed rfl k,?_⟩
  rw [chainDepth (p := recursivePkg) rfl]
  exact decide_eq_false (by omega)

theorem atLimit :
    fits recursivePkg false 64 (.Struct 0) (chain 20) = true ∧
    fits recursivePkg false 64 (.Struct 0) (chain 21) = false := by
  rw [chainDepth (p := recursivePkg) rfl,chainDepth (p := recursivePkg) rfl]
  decide

#print axioms chainDepth
#print axioms wellFormed
#print axioms noUniformDepth
#print axioms atLimit
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
