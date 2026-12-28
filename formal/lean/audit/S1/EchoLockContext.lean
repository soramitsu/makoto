import EchoLockCore
import CallNesting

/-! At a lock site, lifting the root call changes its last return to
    a switch. Ordinary calls use the same control lemma with false. -/
namespace Makoto.S1.EchoLock.Context
open Schema
set_option autoImplicit false
variable {C : Type}

def budget (up : Raw.Config C) (b : Raw.Budget) : Raw.Budget :=
  ⟨up.ticks + b.steps,b.depth + (up.saved.length+1)⟩
abbrev lift (up s : Raw.Config C) := Raw.Nesting.lift true up s
abbrev resume (up : Raw.Config C) (ticks : Nat) := Raw.Nesting.resume up ticks

def event (up : Raw.Config C) (e : Raw.Event C) : Raw.Event C :=
  match e.status with
  | .returned => ⟨e.mark,.switched,resume up e.state.ticks⟩
  | _ => ⟨e.mark,e.status,lift up e.state⟩

theorem step (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (a : Raw.Advice) (up s : Raw.Config C) :
    Raw.step cur p (budget up b) a (lift up s) = event up (Raw.step cur p b a s) :=
  Raw.Nesting.step cur p b a up s true

end Makoto.S1.EchoLock.Context
