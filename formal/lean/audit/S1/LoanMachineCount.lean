import LoanMachineRelease
import LoanMachineTargets

/-! Specialize the loop invariant to the two projected scalar functions.
For every reached return in count the actual event supplies a positive
byte and its predecessor. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
open Sequence.Demo (atIndex)
open Fixture (Row)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 18000000

def decrementer := (prog.fns[6]?).get (by core_refl)
def code := (CoreVC.body decrementer).get (by core_refl)

theorem located : prog.fns[6]? = some decrementer := by core_refl
theorem read : CoreVC.body decrementer = some code := by core_refl

theorem closed : Targets.Closed prog 6 := by
  intro f b index body
  cases Option.some.inj (located.symm.trans index)
  cases Option.some.inj (read.symm.trans body)
  exact (by core_refl : Targets.admits 6 decrementer code.stmts = true)

theorem controlled : [Machine.Task.block count decl.stmts].all (Targets.task 6) = true := by
  core_refl

theorem resultOf {e : Entry.Event} (event : Entry.Answered prog e) (id : e.target = 6) :
    ∃ n, e.args = [n] ∧ (0 < n ∧ n ≤ 255) ∧ e.value = n - 1 := by
  obtain ⟨g,b,found,body,adm,ans⟩ := event
  rw [id] at found
  cases Option.some.inj (located.symm.trans found)
  cases Option.some.inj (read.symm.trans body)
  have size := adm.1
  have arity : decrementer.params.length = 1 := by core_refl
  rw [arity] at size
  obtain ⟨n,ns⟩ := List.length_eq_one_iff.mp size
  have init : Bridge.initial e.args 0 = some n := by rw [ns]; rfl
  obtain ⟨k,slot,fit⟩ := adm.2.1 0 n init
  rw [show CoreVC.slot decrementer 0 = some (.num .U8) by core_refl] at slot
  cases slot
  change 0 ≤ n ∧ n ≤ 255 at fit
  have pre := adm.2.2
  rw [show code.pre = [.bin .gt (.localVar 0) (.lit 0)] by core_refl] at pre
  have post := ans.2.2.1
  have same := ans.2.2.2.2 0 (by rw [arity]; decide)
  rw [show code.post = [.bin .eq .result (.bin .sub (.localVar 0) (.lit 1))] by core_refl] at post
  simp [CoreVC.TrueAt,CoreVC.eval,Bridge.compute,init] at pre
  simp [CoreVC.TrueAt,CoreVC.eval,Bridge.compute,same,init] at post
  exact ⟨n,ns,⟨pre,fit.2⟩,post⟩

theorem reached {n : Int} {x y u v : Row} {m : Nat} {c b : Config} {e : Entry.Event}
    (path : Prefix prog (atIndex 1) Dispatch.route
      (initial (Dispatch.procedureStart n) (Dispatch.input x y u v)) m c)
    (edge : Edge prog (atIndex 1) Dispatch.route c (.pop e) b) :
    e.target = 6 ∧ ∃ w, e.args = [w] ∧ (0 < w ∧ w ≤ 255) ∧ e.value = w - 1 := by
  have ok := Targets.invariant closed controlled path.project
  have id : e.target = 6 := (Targets.preserves closed ok edge.scalar).1
  exact ⟨id,resultOf edge.contract id⟩

#print axioms closed
#print axioms controlled
#print axioms resultOf
#print axioms reached
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
