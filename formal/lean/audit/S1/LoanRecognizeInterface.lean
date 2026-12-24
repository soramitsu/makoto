import LoanCanonicalRulesApplied

/-! Compare the actual graph projection and all three service plans.
Only the two specified structure definitions fit this graph. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

local instance : DecidableEq Value := fun x y =>
  decidable_of_iff (x.same y = true) (Value.same_iff x y)

deriving instance DecidableEq for Schema.Span
deriving instance DecidableEq for Schema.QName
deriving instance DecidableEq for Schema.FieldDef
deriving instance DecidableEq for Schema.StructDef
deriving instance DecidableEq for Schema.LocalOrigin
deriving instance DecidableEq for Schema.LocalDecl
deriving instance DecidableEq for Proj
deriving instance DecidableEq for Place
deriving instance DecidableEq for Operand
deriving instance DecidableEq for Unary
deriving instance DecidableEq for Rvalue
deriving instance DecidableEq for Local
deriving instance DecidableEq for Loans.Loan
deriving instance DecidableEq for Mixed.Plan
deriving instance DecidableEq for Proc
deriving instance DecidableEq for Sequence.Block

def sameTypes : Table → Bool
  | [.Struct rows,.Struct pairs] =>
    decide (rows = Example.rows ∧ pairs = Example.pairs)
  | _ => false

theorem sameTypes_iff (xs : Table) : sameTypes xs = true ↔ xs = Example.types := by
  constructor
  · intro h
    unfold sameTypes at h
    split at h
    · simp only [decide_eq_true_eq] at h
      rw [h.1,h.2]
      rfl
    · contradiction
  · rintro rfl
    unfold Example.types
    simp [sameTypes]

def sameGraph : Option Sequence.Graph → Bool
  | none => false
  | some g => sameTypes g.types && decide (g.entries = (Sequence.Demo.series 1).entries ∧
      g.entry = some 9)

theorem sameGraph_iff (x : Option Sequence.Graph) :
    sameGraph x = true ↔ x = some (Sequence.Demo.series 1) := by
  cases x with
  | none => simp [sameGraph]
  | some g =>
    rcases g with ⟨types,entries,entry⟩
    simp [sameGraph,sameTypes_iff,Sequence.Demo.series]

def connected (p : Schema.Program) : Bool :=
  sameGraph (graph p) && decide (services p = some (loopCall,dispatch,dispatch))

theorem connected_iff (p : Schema.Program) : connected p = true ↔ Interface p := by
  simp only [connected,Interface,sameGraph_iff,Bool.and_eq_true,decide_eq_true_eq]

#print axioms connected_iff
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
