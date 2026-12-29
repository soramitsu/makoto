import HostFiniteDivLemma
import HostFiniteDivExamples
import HostDeclared

/-! Check every generated declaration alongside all executable goals.
    The specification equations hold in every model of this package. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


open ExampleGoals
variable {p : Schema.Program} {bytes : List UInt8}

def declarations (p : Schema.Program) : Bool :=
  ((List.range p.specFns.length).all fun i =>
    (SpecQuestions.goals p i).any fun qs => qs.all fun q => declaration q.obligation) &&
  ((List.range p.lemmas.length).all fun i =>
    (LemmaQuestions.goals p i).any fun qs => qs.all (declaration)) &&
  examples p && recognized p

theorem proved [m : Meaning] (eqs : Follows p m) (ok : declarations p = true) : Declarations p := by
  obtain ⟨tests,accepted⟩ := Bool.and_eq_true_iff.mp ok
  have law := equations eqs accepted
  obtain ⟨both,ex⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨specs,lemmas⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨?_,?_,examplesValid law ex⟩
  · intro i lt
    have answer := List.all_eq_true.mp specs i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => declarationValid law (List.all_eq_true.mp answers q mem)⟩
  · intro i lt
    have answer := List.all_eq_true.mp lemmas i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => declarationValid law (List.all_eq_true.mp answers q mem)⟩

def complete (bytes : List UInt8) : Option Schema.Program := do
  let p ← verify bytes
  guard (declarations p)
  return p

theorem certified (ok : complete bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Declarations m p ∧
      ∀ next, @AllGoals m p next ∧ @Correct m p next := by
  simp only [complete,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,accepted,rfl⟩ := ok
  obtain ⟨unique,model,core⟩ := fromBytes read
  exact ⟨unique,model,fun _ eqs => ⟨proved eqs accepted,core _ eqs⟩⟩

#print axioms certified
end Makoto.S1.HostReserve.VC.Package.DivRem
