import LoanFramePath

/-! Static preservation across the whole evaluator and every prefix
of the continuation machine. An unselected branch, a head or body of
a loop and all pending statements contribute their possible writes. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def untouched (i : Nat) : Structured.Code → Bool
  | .run ops => !(ops.any (writes i))
  | .seq a b | .branch _ a b => untouched i a && untouched i b
  | .loop ops _ body => !(ops.any (writes i)) && untouched i body
  | .skip | .stop _ | .jump _ _ => true

def parked (i : Nat) : Control.Cont (List Loop.Op) → Bool
  | .block code => untouched i code
  | .restart h j body => untouched i (.loop h j body)

def fresh {S : Type} (i : Nat) : Stack S → Bool
  | .enter body k _ _ => untouched i body && k.all (parked i)
  | .unwind _ k => k.all (parked i)

variable {S : Type} {read : S → Frame} {m : Machine S} {o : Nat → Structured.Choice}
  {x y : Stack S} {code : Structured.Code} {i j fuel : Nat}
  {s : S} {r : Control.Done S Value}

theorem clear (free : fresh i x = true) : Clear i (executing x) := by
  intro k mem
  cases x with
  | unwind => contradiction
  | enter command stack t cursor =>
    cases command <;> simp [executing] at mem
    all_goals
      simp [fresh,untouched] at free
      first | exact free.1 k mem | exact free.1.1 k mem

theorem residual (free : fresh i x = true) (step : Control.tick m o x = some y) :
    fresh i y = true := by
  cases x with
  | unwind r stack =>
    cases stack with
    | nil => contradiction
    | cons top rest =>
      cases step
      cases top with
      | block code =>
        cases h : r.label <;> simp [fresh,parked,Control.pop,h] at free ⊢ <;>
          first | exact free | exact free.2
      | restart head j body =>
        cases h : r.label with
        | normal | ret => simp [fresh,parked,Control.pop,h] at free ⊢ <;>
          first | exact free | exact free.2
        | jump b d =>
          cases b <;> cases d <;> simp [fresh,parked,Control.pop,h] at free ⊢ <;>
          first | exact free | exact free.2
  | enter command stack t cursor =>
    have tail := (Bool.and_eq_true_iff.mp free).2
    have body := (Bool.and_eq_true_iff.mp free).1
    cases command with
    | seq =>
      cases step
      have both := Bool.and_eq_true_iff.mp body
      exact Bool.and_eq_true_iff.mpr ⟨both.1,Bool.and_eq_true_iff.mpr ⟨both.2,tail⟩⟩
    | skip | jump => cases step; exact tail
    | stop j =>
      cases j with
      | none => cases step; exact tail
      | some index =>
        cases h : m.result index t <;> simp [Control.tick,h] at step
        subst y; exact tail
    | run ops =>
      cases h : m.run (o cursor) ops t <;> simp [Control.tick,h] at step
      subst y; exact tail
    | branch index yes no =>
      cases h : m.test index t with
      | none => simp [Control.tick,h] at step
      | some b =>
        simp [Control.tick,h] at step
        subst y
        have both := Bool.and_eq_true_iff.mp body
        cases b
        · exact Bool.and_eq_true_iff.mpr ⟨both.2,tail⟩
        exact Bool.and_eq_true_iff.mpr ⟨both.1,tail⟩
    | loop ops index a =>
      cases h : m.run (o cursor) ops t with
      | none => simp [Control.tick,h] at step
      | some u =>
        cases test : m.test index u with
        | none => simp [Control.tick,h,test] at step
        | some b =>
          cases b with
          | false => simp [Control.tick,h,test] at step; subst y; exact tail
          | true =>
            simp [Control.tick,h,test] at step
            subst y
            have inside := (Bool.and_eq_true_iff.mp body).2
            exact Bool.and_eq_true_iff.mpr ⟨inside,Bool.and_eq_true_iff.mpr ⟨body,tail⟩⟩

theorem throughout (law : Respects m read)
    (ran : Control.Path (Control.tick m o) x y) (free : fresh i x = true) :
    fresh i y = true ∧ read (state y) i = read (state x) i := by
  induction ran with
  | done => exact ⟨free,rfl⟩
  | next step _ ih =>
    obtain ⟨last,same⟩ := ih (residual free step)
    exact ⟨last,same.trans (transition law step (clear free))⟩

theorem stack (law : Respects m read) (free : untouched i code = true)
    (path : Control.Path (Control.tick m o) (.enter code [] s j) y) :
    read (state y) i = read s i :=
  (throughout law path (by simp [fresh,free])).2

theorem evaluator (law : Respects m read) (free : untouched i code = true)
    (ran : Control.eval m o fuel code s j = some r) :
    read r.state i = read s i :=
  stack law free (Control.simulation [] ran)

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
