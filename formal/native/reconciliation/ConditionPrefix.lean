import ConditionTrajectory

/-! Finite runs from any flat state. Check the address *and* word again
after each commit, including self-modifying stores. Report the exact
state before an unsupported fetch or an unsuccessful instruction.
This is a coverage boundary, not an architectural exception model. -/
namespace NiuePay.Prefix
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (State fetch commit)
open HiddenRegisters (sites)
open RetailDecode (Effect)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

inductive Stop where
  | budget
  | unavailable
  | outside (word : Nat)
  | failed (word : Nat)
  deriving DecidableEq

structure Result where
  stop : Stop
  state : State
  trace : List Effect

def independent (s : State) : Option Effect := do
  let w ← fetch s.bytes s.pc
  RetailDecode.execute (inflate s.regs) s.bytes s.pc w

def run (execute : State → Option Effect) : Nat → State → Result
  | 0, s => ⟨.budget,s,[]⟩
  | n+1, s =>
    match fetch s.bytes s.pc with
    | none => ⟨.unavailable,s,[]⟩
    | some w =>
      if (s.pc,w) ∈ sites then
        match execute s with
        | none => ⟨.failed w,s,[]⟩
        | some e =>
          let t := run execute n (commit s e)
          { t with trace := e::t.trace }
      else ⟨.outside w,s,[]⟩

theorem localEq (o : Origin) (s : State) (w : Nat)
    (code : fetch s.bytes s.pc = some w) (covered : (s.pc,w) ∈ sites) :
    Condition.effect o s = independent s := by
  rw [Condition.effectEq]
  simp only [Body.effect,independent,code,bind,Option.bind_some]
  exact Body.faithful covered o _ _

theorem compare (o : Origin) (n : Nat) (s : State) :
    run (Condition.effect o) n s = run independent n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,run]
    split
    · rfl
    · rename_i w code
      split
      · rename_i covered
        rw [localEq o s w code covered]
        split
        · rfl
        · rw [ih]
      · rfl

theorem same (n : Nat) (s : State) :
    run (Condition.effect .sail) n s = run (Condition.effect .generated) n s := by
  rw [compare,compare]

def Boundary (exec : State → Option Effect) (n : Nat) (r : Result) : Prop :=
  r.trace.length ≤ n ∧ match r.stop with
    | .budget => r.trace.length = n
    | .unavailable => r.trace.length < n ∧ fetch r.state.bytes r.state.pc = none
    | .outside w => r.trace.length < n ∧ fetch r.state.bytes r.state.pc = some w ∧
        (r.state.pc,w) ∉ sites
    | .failed w => r.trace.length < n ∧ fetch r.state.bytes r.state.pc = some w ∧
        (r.state.pc,w) ∈ sites ∧ exec r.state = none

theorem prepend (exec : State → Option Effect) (n : Nat) (t : Result) (e : Effect)
    (ok : Boundary exec n t) : Boundary exec (n+1) {t with trace := e::t.trace} := by
  cases t with
  | mk reason state trace =>
    cases reason <;> simp only [Boundary,List.length_cons,Nat.add_le_add_iff_right,
      Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff] at * <;> assumption

theorem boundary (exec : State → Option Effect) (n : Nat) (s : State) :
    Boundary exec n (run exec n s) := by
  induction n generalizing s with
  | zero => exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    rw [run]
    split
    · exact ⟨Nat.zero_le _,Nat.zero_lt_succ _,by assumption⟩
    · split
      · split
        · exact ⟨Nat.zero_le _,Nat.zero_lt_succ _,by assumption,by assumption,by assumption⟩
        · exact prepend _ _ _ _ (ih _)
      · exact ⟨Nat.zero_le _,Nat.zero_lt_succ _,by assumption,by assumption⟩

/-- The external coverage test never forces a step in the underlying
machine. Its actual unguarded advance reaches exactly this stopping state. -/
theorem actual (o : Origin) (n : Nat) (s : State) :
    let r := run independent n s
    Condition.advance o r.trace.length s = some r.state := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run]
    split
    · rfl
    · rename_i w code
      split
      · rename_i covered
        split
        · rfl
        · rename_i e edge
          let t := run independent n (commit s e)
          have step : Condition.step o s = some (commit s e) := by
            rw [Condition.step,localEq o s w code covered,edge]
            rfl
          change (Condition.step o s).bind (Condition.advance o t.trace.length) = some t.state
          rw [step,Option.bind_some]
          exact ih _
      · rfl

theorem arbitrary (n : Nat) (s : State) :
    ∃ t, run independent n s = t ∧ ∀ o,
      run (Condition.effect o) n s = t ∧ Boundary (Condition.effect o) n t ∧
      Condition.advance o t.trace.length s = some t.state := by
  refine ⟨_,rfl,fun o => ⟨compare o n s,?_,actual o n s⟩⟩
  rw [← compare o]
  exact boundary _ _ _

#print axioms localEq
#print axioms compare
#print axioms same
#print axioms boundary
#print axioms actual
#print axioms arbitrary
end NiuePay.Prefix
