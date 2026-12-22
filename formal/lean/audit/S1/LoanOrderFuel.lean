import LoanOrderStack

/-! A successful run can be replayed without increasing the recursion
or loop budget. Safety of the final history gives safety of every
intermediate state by the independent continuation-machine proof. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {o : Nat → Structured.Choice} {c : Structured.Code}
  {i f : Nat} {s : State} {r : Control.Done State Value}

theorem start (ok : Control.eval (model p) o f c s i = some r)
    (good : Safe r.state.history) : Safe s.history :=
  earlier (after_path (Control.simulation [] ok)) good

theorem budget (link : Structured.Interface p)
    (ok : Control.eval (model p) o f c s i = some r) (good : Safe r.state.history)
    (other : Nat → Structured.Choice) :
    Control.eval (model p) other f c s i = some r := by
  induction f generalizing c s i r with
  | zero => contradiction
  | succ f ih =>
    cases c with
    | skip | jump => exact ok
    | stop j => cases j <;> exact ok
    | run ops =>
      cases used : (model p).run (o i) ops s with
      | none => simp [Control.eval,used] at ok
      | some t =>
        simp [Control.eval,used] at ok
        subst r
        have replay : (model p).run (other i) ops s = some t :=
          straight (a := o i) (before := s) (after := t) (ops := ops) link good used _
        simp [Control.eval,replay]
    | branch j yes no =>
      cases test : (model p).test j s <;> simp [Control.eval,test] at ok
      simp [Control.eval,test,ih ok good]
    | seq a b =>
      have full := Control.simulation [] ok
      cases left : Control.eval (model p) o f a s i with
      | none => simp [Control.eval,left] at ok
      | some t =>
        have safety : Safe t.state.history :=
          earlier (after_path (full.resume rfl
            (.next rfl (Control.simulation [.block b] left)))) good
        have again := ih left safety
        obtain ⟨exit,state,j⟩ := t
        cases exit with
        | normal =>
          simp [Control.eval,left] at ok
          simp [Control.eval,again,ih ok good]
        | ret | jump =>
          simp [Control.eval,left] at ok
          subst r
          simp [Control.eval,again]
    | loop ops j body =>
      have full := Control.simulation [] ok
      cases used : (model p).run (o i) ops s with
      | none => simp [Control.eval,used] at ok
      | some t =>
        cases test : (model p).test j t with
        | none => simp [Control.eval,used,test] at ok
        | some condition =>
          cases condition with
          | false =>
            simp [Control.eval,used,test] at ok
            subst r
            have replay : (model p).run (other i) ops s = some t :=
              straight (a := o i) (before := s) (after := t) (ops := ops) link good used _
            simp [Control.eval,replay,test]
          | true =>
            cases bodyRun : Control.eval (model p) o f body t (i+1) with
            | none => simp [Control.eval,used,test,bodyRun] at ok
            | some u =>
              have safety : Safe u.state.history :=
                earlier (after_path (full.resume rfl
                  (.next (by simp [Control.tick,used,test])
                    (Control.simulation [.restart ops j body] bodyRun)))) good
              have replay : (model p).run (other i) ops s = some t :=
                straight (a := o i) (before := s) (after := t) (ops := ops)
                  link (start bodyRun safety) used _
              have again := ih bodyRun safety
              obtain ⟨exit,state,k⟩ := u
              cases exit with
              | normal =>
                simp [Control.eval,used,test,bodyRun] at ok
                simp [Control.eval,replay,test,again,ih ok good]
              | ret =>
                simp [Control.eval,used,test,bodyRun] at ok
                subst r
                simp [Control.eval,replay,test,again]
              | jump leave depth =>
                cases depth with
                | succ d =>
                  cases leave <;> simp [Control.eval,used,test,bodyRun] at ok <;> subst r <;>
                    simp [Control.eval,replay,test,again]
                | zero =>
                  cases leave with
                  | true =>
                    simp [Control.eval,used,test,bodyRun] at ok
                    subst r
                    simp [Control.eval,replay,test,again]
                  | false =>
                    simp [Control.eval,used,test,bodyRun] at ok
                    simp [Control.eval,replay,test,again,ih ok good]

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
