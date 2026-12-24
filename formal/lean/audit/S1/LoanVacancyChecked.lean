import LoanVacancyTrace
import LoanMachineCombined
import LoanMachineReached
import LoanWeightsExecution

/-! Count uses the combined certificates for the array graph and for
the scalar machine. Positive inputs expose an actual pending, vacant
caller slot just before a verified pop with the expected array reply. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

def Observed (n : Int) (x y u v : Row) (choose : Schedule) : Prop :=
  ∃ j c b e a stack, j < 16 ∧
    execute prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) j = some c ∧
    c.memory.saved = a::stack ∧ a.base 0 = none ∧
    next prog (atIndex 1) Dispatch.route (choose j) c = some (.pop e,b) ∧
    e.target = 6 ∧ e.args = [n] ∧ e.value = n-1 ∧
    ∃ x' y' u' v', c.memory.current.frame = Example.outerInput x' y' u' v' ∧
      b.memory.current.frame 0 = some (Combined.written x' y' u' v')

private theorem pending_slot {c b : Config} {e : Entry.Event}
    (eff : Effect (atIndex 1) Dispatch.route (.pop e) c.memory b.memory) :
    ∃ a stack, (physical c).memory.saved = a::stack ∧ a.base 0 = none := by
  have saved : ∀ m u, Effect (atIndex 1) Dispatch.route (.pop e) m u →
      ∃ a stack, (shadow m).saved = a::stack ∧ a.base 0 = none := by
    intro m u h
    cases h with
    | pop chosen _ _ _ _ _ _ _ _ _ =>
      subst_vars
      exact ⟨_,_,rfl,rfl⟩
  exact saved _ _ eff

theorem observed {n : Int} {x y u v : Row} {t : Bridge.State} {j : Nat} {w : Frame}
    {choose : Schedule} (h : Combined.Paired n x y u v t j w) (dom : 0 < n ∧ n ≤ 255)
    (ok : Permitted choose) : Observed n x y u v choose := by
  obtain ⟨k,b,e,d,early,path,st,args⟩ := Combined.extract (Combined.first dom) .nil
  obtain ⟨mem,ran,prev⟩ := Total.realizes h ok path
  rcases (Total.progress h _ _ prev).2.2 with ⟨_,terminal,_⟩ | ⟨_,l,z,verified⟩
  · cases terminal
    contradiction
  have label := (Prod.mk.inj (Option.some.inj (st.symm.trans verified.scalar))).1
  subst l
  obtain ⟨target,q,actual,_,val⟩ := Combined.reached prev verified
  cases List.cons.inj (args.symm.trans actual) |>.1
  obtain ⟨a,stack,saved,empty⟩ := pending_slot verified.memory
  have slots := Combined.pop_slot verified.memory
  refine ⟨k,_,_,e,a,stack,early,?_,saved,empty,edge verified (ok k),
    target,args,val,slots⟩
  exact (follows h ok).trans (by rw [ran]; rfl)

theorem count (n : Int) (dom : 0 ≤ n ∧ n ≤ 255) (x y u v : Row) :
    ∃ t j w, CoreVC.Calls.Answer CoreVC.Native.Example.CheckedMixed.count decl [n] t n ∧
      Combined.Paired n x y u v t j w ∧
      (∀ k c, Path prog (atIndex 1) Dispatch.route (Combined.start n x y u v) k c → Vacant c) ∧
      ∀ choose, Permitted choose →
        execute prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) j =
          some (last (Dispatch.input x y u v) t w) ∧
        (∀ k > j, execute prog (atIndex 1) Dispatch.route choose (Combined.start n x y u v) k = none) ∧
        (0 < n → Observed n x y u v choose) := by
  have borrower := (Sequence.Demo.equivalent 1).2.2.mp
    Sequence.Certificates.Link.Combined.closed
  obtain ⟨t,answer,finished⟩ := Bridge.LoanGoals.LoanWeights.safe n dom
  obtain ⟨j,w,ok⟩ := Dispatch.run borrower x y u v rfl finished
  refine ⟨t,j,w,answer,ok,fun _ _ path => (progress ok path).1,?_⟩
  intro choose legal
  obtain ⟨_,done,stop⟩ := total ok legal
  exact ⟨done,stop,fun pos => observed ok ⟨pos,dom.2⟩ legal⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
