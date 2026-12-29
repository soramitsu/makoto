import ValidatorBridgeLemmas
import ValidatorBridgeSpec
import ValidatorBridgeRefine

/-! The four call_graphs decisions for expressions representable in
    Schema.Program. The executable and lemma visitors omit self edges
    during DFS. Specification and predicate graphs reject them. -/
namespace Makoto.S1.ValidatorBridge.Graphs
open Schema
set_option autoImplicit false

def check (p : Schema.Program) : Bool :=
  (traverse (Visitor.table p)).isSome &&
  (traverse (Visitor.Ghost.table p)).isSome &&
  Strict.check (Specification.graph p) &&
  Strict.check (Refinement.graph p)

def Ranks (p : Schema.Program) : Prop :=
  (∃ level, Descends p level) ∧
  (∃ level, Visitor.Ghost.Descends p level) ∧
  (∃ level, Strict.Decreases p.specFns (Specification.DependsOn p) level) ∧
  (∃ level, Strict.Decreases p.types (Refinement.Requires p) level)

def passes (g : Graph) : Prop := Stack.Run g (Stack.start g) .success

def selfDependency (g : Graph) : Prop := ∃ (i : Nat) (js : List Nat), g[i]? = some js ∧ i ∈ js

def Diagnostics (p : Schema.Program) : Prop :=
  Cycle (Visitor.table p) ∨ Cycle (Visitor.Ghost.table p) ∨
  selfDependency (Specification.graph p) ∨ Cycle (Specification.graph p) ∨
  selfDependency (Refinement.graph p) ∨ Cycle (Refinement.graph p)

variable {p : Schema.Program} {g : Graph}

theorem iterative : check p = true ↔
    passes (Visitor.table p) ∧ passes (Visitor.Ghost.table p) ∧
    (¬ selfDependency (Specification.graph p) ∧ passes (Specification.graph p)) ∧
    (¬ selfDependency (Refinement.graph p) ∧ passes (Refinement.graph p)) := by
  simp only [check,Bool.and_eq_true,Strict.stack_iff,passes,Stack.success_iff,and_assoc]
  simp [selfDependency]

theorem check_iff : check p = true ↔ Ranks p := by
  simp only [check,Bool.and_eq_true,Ranks,← Stack.success_iff,Visitor.accepted_iff,
    Visitor.Ghost.accepted_iff,Specification.accepted_iff,Refinement.accepted_iff,and_assoc]

private theorem fails : ¬ passes g ↔ Cycle g := by
  rw [passes,Stack.success_iff,← cycle_iff]
  cases traverse g <;> simp

theorem rejected_iff : check p = false ↔ Diagnostics p := by
  have good : check p = true ↔ ¬ Diagnostics p := by
    simp [iterative,Diagnostics,← fails,and_assoc]
  rw [← Bool.not_eq_true,good,Classical.not_not]

open Raw Raw.Full Raw.Full.Goal

/-- For a successful declaration graph check, the ordinary call rules
    and complete evidence table still have to succeed on the same program. -/
theorem package [Meaning] {α : Type} {r : Package.Replay α} {bytes : List UInt8}
    {fuel : Nat} {rows : List (List α)} (read : decodeAt fuel bytes = some p)
    (calls : Calls.accepts handed p = true) (graphs : check p = true)
    (valid : Package.table r p rows = true) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Package.Correct p :=
  Visitor.package read calls (iterative.mp graphs).1 valid

#print axioms iterative
#print axioms check_iff
#print axioms rejected_iff
#print axioms package
end Makoto.S1.ValidatorBridge.Graphs
