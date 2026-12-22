import LoanCounterRelease
import LoanWeightsExecution

/-! Compose the mixed receipt proofs directly with the two execution
models. The byte and the array are independently quantified. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture (Row)
open CoreVC.Native.Example.CheckedMixed
open Sequence.Demo (atIndex)
open Sequence.Certificates.Link
open Bridge.LoanGoals
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 14000000

theorem from_files (n : Int) (dom : 0 ≤ n ∧ n ≤ 255) (x y u v : Row) :
    ∃ t j w, Result n x y u v t j w := by
  have borrower := (Sequence.Demo.equivalent 1).2.2.mp
    Sequence.Certificates.Link.Combined.closed
  obtain ⟨t,answer,finished⟩ := LoanWeights.safe n dom
  obtain ⟨j,w,ok⟩ := Dispatch.run borrower x y u v rfl finished
  exact ⟨t,j,w,answer,ok,fun _ _ _ _ _ => calls ok,final_dispatch ok⟩

/-- Both receipt proofs justify the product run. The direct reduction
uses the original local numbers and preserves the slot of the previous
step until the next return. -/
def Sound (p : Schema.Program) :=
  Corresponds p prog ∧ Loop.program p = some Loop.code ∧
  ∀ n : Nat, n ≤ 255 → ∀ x y u v,
    (∃ t j w, Result n x y u v t j w) ∧
    ∀ o, Loop.Legal o →
      Loop.Post n (written x y u v) (Loop.answer n x y u v) ∧
      ∀ fuel, Loop.run p o fuel n (rows x y u v) =
        if n < fuel then some (Loop.answer n x y u v) else none

theorem checked_program : Sound merged := by
  refine ⟨linked,Loop.actual_code,?_⟩
  intro n dom x y u v
  refine ⟨from_files _ (by omega) _ _ _ _,fun o legal => ?_⟩
  obtain ⟨r,post,all⟩ := Loop.certified linked Loop.actual_code dom legal x y u v
  have h := all (n+1)
  rw [Loop.direct dom legal] at h
  have eq : Loop.answer n x y u v = r := by simpa using h
  exact ⟨eq.symm ▸ post,fun _ => Loop.direct dom legal _ _ _ _ _⟩

#print axioms from_files
#print axioms checked_program
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
