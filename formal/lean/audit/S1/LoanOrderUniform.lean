import LoanOrderFuel

/-! The return value, entire final frame, call records, nested events
and cursor are independent of every legal choice schedule. This includes
an exact equality of evaluators at all fuel values and both directions
of the small-step prefix relation. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

abbrev Schedule := Nat → Structured.Choice

def plain : Schedule := fun _ => ⟨Sequence.plain,Sequence.ordinary⟩

structure Uniform (p : Schema.Program) (id limit : Nat) (s : Frame)
    (v : Option Value) (t : State) (i : Nat) : Prop where
  execution : ∀ o, Execution p id limit s o v t i
  fuel : ∀ a b f, run p id limit a s f = run p id limit b s f
  paths : ∀ code, Structured.decode p id limit = some code →
    ∀ a b z, Control.Path (Control.tick (model p) a) (.enter code [] ⟨s,[]⟩ 0) z ↔
      Control.Path (Control.tick (model p) b) (.enter code [] ⟨s,[]⟩ 0) z

variable {p : Schema.Program} {id limit i : Nat} {s : Frame} {t : State}
  {v : Option Value} {a b : Schedule} {code : Structured.Code}

theorem terminal (first : Execution p id limit s a v t i)
    (read : Structured.decode p id limit = some code) :
    Control.Path (Control.tick (model p) a) (.enter code [] ⟨s,[]⟩ 0)
      (.unwind ⟨.ret v,t,i⟩ []) := by
  obtain ⟨f,runAll⟩ := first.eval
  have ran := (runAll f (Nat.le_refl _)).1
  simp [run,read] at ran
  exact Control.simulation [] ran

theorem identical (link : Structured.Interface p)
    (first : Execution p id limit s a v t i)
    {w : Option Value} {u : State} {j : Nat} (second : Execution p id limit s b w u j) :
    v = w ∧ t = u ∧ i = j := by
  obtain ⟨_,read,_⟩ := first.stack
  have replay := path (y := .unwind ⟨.ret v,t,i⟩ []) link first.safe (terminal first read) b
  have eq := unique replay (terminal second read)
  simpa using eq

theorem rerun (link : Structured.Interface p)
    (first : Execution p id limit s a v t i)
    {f : Nat} {r : Control.Done State Value}
    (ok : run p id limit a s f = some r) (b : Schedule) :
    run p id limit b s f = some r := by
  obtain ⟨_,read,_⟩ := first.stack
  simp [run,read] at ok ⊢
  have same := unique (Control.simulation [] ok) (terminal first read)
  subst r
  exact budget link ok first.safe b

theorem uniform (link : Structured.Interface p) (all : ∀ o, Execution p id limit s o v t i) :
    Uniform p id limit s v t i := by
  refine ⟨all,?_,?_⟩
  · intro a b f
    cases left : run p id limit a s f with
    | some r => exact (rerun link (all a) left b).symm
    | none =>
      cases right : run p id limit b s f with
      | none => rfl
      | some r =>
        have again := rerun link (all b) right a
        rw [left] at again
        contradiction
  intro code read a b z
  have good (o : Schedule)
      (seen : Control.Path (Control.tick (model p) o) (.enter code [] ⟨s,[]⟩ 0) z) :
      Safe (log z) :=
    earlier (after_path ((terminal (all o) read).resume rfl seen)) (all o).safe
  exact ⟨fun seen => path link (good a seen) seen b,
    fun seen => path link (good b seen) seen a⟩

theorem checked {init : Frame → Prop} {result : Option Value → Frame → Prop}
    (link : Structured.Interface p) (valid : Structured.Valid p id limit init result)
    (entry : init s) :
    ∃ v, ∃ t : State, ∃ i, result v t.frame ∧ Uniform p id limit s v t i := by
  obtain ⟨v,t,i,post,first⟩ := safe link valid entry plain
  refine ⟨v,t,i,post,uniform link ?_⟩
  intro o
  obtain ⟨w,u,j,_,second⟩ := safe link valid entry o
  obtain ⟨rfl,rfl,rfl⟩ := identical link first second
  exact second

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
