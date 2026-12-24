import LoanTraceStack

/-! Any accepted structured Core body with the linked call plans and
typed local obligations executes successfully in both semantics, with
the same return, locals and choice cursor. Every reachable stack has a
safe history and admits completion to the same result. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {id limit : Nat} {init : Frame → Prop} {s : Frame}
  {result : Option Value → Frame → Prop}

def post (goal : Option Value → State → Prop) : Control.Post State Value
  | .ret v => goal v
  | _ => fun _ => False

structure Execution (p : Schema.Program) (id limit : Nat) (s : Frame)
    (o : Nat → Structured.Choice) (v : Option Value) (t : State) (i : Nat) : Prop where
  safe : Safe t.history
  preserved : t.frame 0 = s 0
  eval : ∃ bound, ∀ fuel, bound ≤ fuel →
    run p id limit o s fuel = some ⟨.ret v,t,i⟩ ∧
    Structured.execute p id limit o s fuel = some ⟨.ret v,t.frame,i⟩
  stack : ∃ code, Structured.decode p id limit = some code ∧
    ∀ z, Control.Path (Control.tick (model p) o) (.enter code [] ⟨s,[]⟩ 0) z →
      Safe (log z) ∧ Extends (log z) t.history ∧
      Control.Path (Control.tick (model p) o) z (.unwind ⟨.ret v,t,i⟩ []) ∧
      (z = .unwind ⟨.ret v,t,i⟩ [] ∨ ∃ next, Control.tick (model p) o z = some next)

theorem safe (link : Structured.Interface p) (valid : Structured.Valid p id limit init result)
    (start : init s) (o : Nat → Structured.Choice) :
    ∃ v, ∃ t : State, ∃ i, result v t.frame ∧ Execution p id limit s o v t i := by
  obtain ⟨l,code,_,decoded,proof⟩ := valid
  have ok := transfer (s := ⟨s,[]⟩)
    (q' := post (fun v t => result v t.frame ∧ t.frame 0 = s 0 ∧ Safe t.history))
    link (proof s start) (by simp [Safe])
    (by intro e t goal same good; cases e <;> first | exact False.elim goal | exact ⟨goal,same,good⟩)
  obtain ⟨⟨label,t,i⟩,goal,n,exec⟩ := Control.sound (o := o) (i := 0) ok
  cases label with
  | normal | jump => exact False.elim goal
  | ret v =>
    obtain ⟨resultOk,arg,checked⟩ := goal
    have ran (fuel : Nat) (enough : n ≤ fuel) :
        Control.eval (model p) o fuel code ⟨s,[]⟩ 0 = some ⟨.ret v,t,i⟩ :=
      projects monitored (exec _ enough)
    refine ⟨v,t,i,resultOk,checked,arg,⟨n,fun fuel enough => ?_⟩,code,decoded,?_⟩
    · have old := projects original (exec fuel enough)
      simp [run,Structured.execute,Structured.interface_model link,decoded,ran fuel enough,old,observe]
    intro z reached
    have all := Control.simulation [] (ran n (Nat.le_refl _))
    have completes := all.resume rfl reached
    have logged := after_path completes
    refine ⟨earlier logged checked,logged,completes,?_⟩
    rcases all.progress rfl reached with halted | ⟨b,tick,_⟩
    · exact .inl halted
    exact .inr ⟨b,tick⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
