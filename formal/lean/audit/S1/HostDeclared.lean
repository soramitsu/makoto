import HostFiniteDerived
import DataSpecQuestions
import DataLemmaQuestions

/-! The body theorem and the independent declaration questions must
    refer to the same decoded program and the same interpretation. -/
namespace Makoto.S1.HostReserve.VC.Package
open Raw.Full Raw.Full.Goal
set_option autoImplicit false

def Declarations [Meaning] (p : Schema.Program) : Prop :=
  (∀ i, i < p.specFns.length → ∃ qs, SpecQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.obligation.Valid p) ∧
  (∀ i, i < p.lemmas.length → ∃ qs, LemmaQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.Valid p) ∧
  ExampleGoals.Scalar.Verified p

def Certified (bytes : List UInt8) (p : Schema.Program) : Prop :=
  (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Declarations m p ∧
      ∀ next, @AllGoals m p next ∧ @Correct m p next

theorem Certified.witness {bytes : List UInt8} {p : Schema.Program}
    (checked : Certified bytes p) :
    ∃ m, Follows p m ∧ @Declarations m p ∧ ∀ next, @Correct m p next := by
  obtain ⟨m,eqs⟩ := checked.2.1
  have facts := checked.2.2 m eqs
  exact ⟨m,eqs,facts.1,fun next => (facts.2 next).2⟩

end Makoto.S1.HostReserve.VC.Package
