import LoanOrder

/-! Replay an arbitrary prefix by switching the schedule at every
structured block. Only the endpoint's history needs a validity proof.
Every earlier history is an ordered initial segment of that endpoint. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {x y z : Stack} {o : Nat → Structured.Choice}

theorem tick (link : Structured.Interface p) (good : Safe (log y))
    (step : Control.tick (model p) o x = some y) (other : Nat → Structured.Choice) :
    Control.tick (model p) other x = some y := by
  cases x with
  | unwind _ stack =>
    cases stack <;> exact step
  | enter code stack state i =>
    cases code with
    | skip | seq | jump | branch => exact step
    | stop j => cases j <;> exact step
    | run ops =>
      cases used : (model p).run (o i) ops state with
      | none => simp [Control.tick,used] at step
      | some t =>
        simp [Control.tick,used] at step
        subst y
        have again : (model p).run (other i) ops state = some t :=
          straight (a := o i) (ops := ops) (before := state) (after := t) link good used _
        simp [Control.tick,again]
    | loop ops j body =>
      cases used : (model p).run (o i) ops state with
      | none => simp [Control.tick,used] at step
      | some t =>
        cases h : (model p).test j t with
        | none => simp [Control.tick,used,h] at step
        | some b =>
          have safe : Safe t.history := by
            cases b <;> simp [Control.tick,used,h] at step <;> subst y <;> exact good
          have again : (model p).run (other i) ops state = some t :=
            straight (a := o i) (ops := ops) (before := state) (after := t) link safe used _
          simpa [Control.tick,used,again] using step

theorem path (link : Structured.Interface p) (good : Safe (log y))
    (ran : Control.Path (Control.tick (model p) o) x y) (other : Nat → Structured.Choice) :
    Control.Path (Control.tick (model p) other) x y := by
  induction ran with
  | done => exact .done _
  | next step rest ih =>
    exact .next (tick link (earlier (after_path rest) good) step other) (ih good)

theorem unique {r r' : Control.Done State Value}
    (first : Control.Path (Control.tick (model p) o) x (.unwind r []))
    (second : Control.Path (Control.tick (model p) o) x (.unwind r' [])) : r = r' := by
  cases first.resume rfl second with
  | done => rfl
  | next edge _ => contradiction

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
