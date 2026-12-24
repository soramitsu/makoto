import LoanInnerDispatch
import LoanControlLayout

/-! Source-ordered calls annotate the actual invoking and receiving
frames. Each step holds both the count frame and the step frame during
dispatch. A direct dispatch holds just its caller. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

structure Record where
  outer : Option Frame
  held : Frame
  entry : Frame
  reply : Frame
  returned : Frame
  resumed : Frame
  events : List Inner.Event

def fire (g : Sequence.Graph) (o : Sequence.Orders) (q : Mixed.Plan) (s : Frame) :
    Option Record := do
  let (held,entry) ← send s q
  let (out,es) ← Inner.simulate (g.env Sequence.Demo.rank) o
    (Sequence.Demo.rank q.id + 1) q.id entry
  let returned ← Mixed.finish q held out .unit
  return ⟨none,held,entry,out,returned,returned,es⟩

def exitCall (p : Schema.Program) (o : Sequence.Orders) (s : Frame) : Option Record := do
  let g ← graph p
  let (_,q,_) ← Structured.services p
  fire g o q s

def stepCall (p : Schema.Program) (o : Sequence.Orders) (s : Frame) : Option Record := do
  let g ← graph p
  let (q,_,beforeSub) ← Structured.services p
  let (base,entry) ← send s {q with dst := none}
  let r ← fire g o beforeSub entry
  let z ← decrement r.returned
  let resumed ← Mixed.finish q base r.returned z
  return {r with outer := some base, resumed}

structure State where
  frame : Frame
  history : List Record

/-- Prepend each completed call. The head is the latest return. -/
def save (s : State) (r : Record) := State.mk r.resumed (r :: s.history)

def perform (p : Schema.Program) (o : Sequence.Orders) (s : State) : Loop.Op → Option State
  | .step => (stepCall p o s.frame).map (save s)
  | .dispatch => (exitCall p o s.frame).map (save s)
  | k => (Loop.applyOp p o s.frame k).map fun t => ⟨t,s.history⟩

def block (p : Schema.Program) (o : Sequence.Orders) (ops : List Loop.Op) (s : State) :=
  ops.foldlM (perform p o) s

def model (p : Schema.Program) : Control.Model State (List Loop.Op) Structured.Choice Value where
  run c ops s := block p c.val ops s
  test j s := (Structured.model p).test j s.frame
  result j s := s.frame j

def run (p : Schema.Program) (id syntaxFuel : Nat) (o : Nat → Structured.Choice)
    (s : Frame) (fuel : Nat) : Option (Control.Done State Value) := do
  let code ← Structured.decode p id syntaxFuel
  Control.eval (model p) o fuel code ⟨s,[]⟩ 0

structure Dispatch (x y u v : Row) (r : Record) : Prop where
  empty : r.held 1 = none
  input : r.entry = Example.outerInput x y u v
  output : r.reply 0 = some (written x y u v)
  writtenBack : r.returned 1 = some (written x y u v)
  safe : Inner.SafeTrace (atIndex 1) r.events
  sites : r.events.map Inner.view = Inner.pattern
  contents : r.events.map Inner.slots = Inner.expectedSlots x y u v

inductive Restored (s : Frame) (r : Record) : Prop where
  | direct {x y u v} : s 1 = some (rows x y u v) → Dispatch x y u v r →
      r.outer = none → r.held = suspend s →
      r.returned = bindArray s (written x y u v) → r.resumed = r.returned →
      Restored s r
  | step {x y u v} {j : Int} : s 1 = some (rows x y u v) →
      s 2 = some (.num .u8 j) → 0 < j → j ≤ 255 → Dispatch x y u v r →
      r.outer = some (suspend s) →
      r.held = suspend (argument j (rows x y u v)) →
      r.returned = bindArray (argument j (rows x y u v)) (written x y u v) →
      r.resumed = setSlot (bindArray s (written x y u v)) 5 (some (.num .u8 (j-1))) →
      Restored s r

def Safe (log : List Record) : Prop := ∀ r ∈ log, ∃ s, Restored s r

theorem hidden {r : Record} {s : Frame} (ok : Restored s r) :
    r.held 1 = none ∧ ∀ b, r.outer = some b →
      b 1 = none ∧ b 5 = s 5 ∧ b 2 = s 2 := by
  cases ok with
  | direct _ h none _ _ _ => exact ⟨h.empty,by simp [none]⟩
  | step _ _ _ _ h base _ _ _ =>
    refine ⟨h.empty,fun b seen => ?_⟩
    cases Option.some.inj (seen.symm.trans base)
    exact ⟨rfl,rfl,rfl⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
