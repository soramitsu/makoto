import LoanCanonicalRules

/-! Validate both decoded releases and the entire synthetic family. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Contracts
open Lengths.SourceValues (Octet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace Infer

theorem earlier_promises : promises program = some ([],[countClaim]) := by core_refl
theorem new_promises : promises Release.actual = some ([],[countClaim]) := by core_refl

theorem earlier_test : accepts program .innerLoop 13 2 = true :=
  exact_test.mpr ⟨Nested.declared,Nat.le_refl _,Canonical.earlier,earlier_promises,step_spec⟩

theorem latest_test : accepts Release.actual Release.fragment 16 3 = true :=
  exact_test.mpr ⟨Release.layout,Nat.le_refl _,Release.parsed,new_promises,Release.declared_step⟩

theorem earlier_result {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Frames.Complete program 9 13 .innerLoop 2 (argument n r.value) (Outcome program n r) :=
  all_schedules linked_services earlier_test fit r

theorem latest_result {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Frames.Complete Release.actual 9 16 Release.fragment 3
      (argument n r.value) (Outcome Release.actual n r) :=
  all_schedules Release.linked latest_test fit r

theorem all_tests (f : Fragment) :
    accepts (witness f) f (depth f+8) (width f) = true := by
  apply exact_test.mpr
  refine ⟨layout_ok f,Nat.le_refl _,Canonical.parsed f,?_,?_⟩
  · simp only [promises,present,bind,Option.bind_some,replace]
    rfl
  · rfl

theorem every (f : Fragment) {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Frames.Complete (witness f) 9 (depth f+8) f (width f)
      (argument n r.value) (Outcome (witness f) n r) :=
  all_schedules (services_ok f) (all_tests f) fit r

theorem too_short : accepts Release.actual Release.fragment 16 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have bad := (exact_test.mp ok).room
  change 3 ≤ 2 at bad
  omega

theorem wrong_tree :
    accepts Release.actual (.seq .dispatch (.choose .resume .innerLoop)) 16 3 = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => Samples.wrong_guard (exact_test.mp ok).code

#print axioms earlier_result
#print axioms latest_result
#print axioms all_tests
#print axioms every
#print axioms too_short
#print axioms wrong_tree
end Infer
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
