import HostScheduleModel
import HostTypedForkInstruction

/-! A live execution of a decoded spawn or task join has paid for its
    instruction. The pre-lock switch cannot hide a fault at either site. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {a : Answer V} {y : Raw.Config C}

private theorem direct {stmt : Stmt} (what : Typed.Fork.kind (decode p stmt)) :
    Raw.locking stmt = false ∧
    ∀ ad : Raw.Advice, ad.failed = true → Raw.plan p ad stmt = .fault .leaf := by
  cases tag : stmt.kind <;> simp [decode,tag,Typed.Fork.kind] at what
  · rename_i callee _ _
    cases callee
    refine ⟨by simp [Raw.locking,tag],?_⟩
    intro ad bad
    simp [Raw.plan,tag,Raw.invoke,bad]
  · refine ⟨by simp [Raw.locking,tag],?_⟩
    intro ad bad
    simp [Raw.plan,tag,bad]

theorem funded (what : Typed.Fork.kind (command cur p y))
    (noFault : ∀ why, (event cur p b s a y).status ≠ .abort why) :
    a.localStep.failed = false ∧ s.spent + 1 ≤ b.steps := by
  cases stack : y.live.stack with
  | nil => simp [Typed.Fork.kind,command,stack] at what
  | cons head tail =>
    cases head with
    | loop => simp [Typed.Fork.kind,command,stack] at what
    | block code =>
      cases fetched : cur.fetch code with
      | none => simp [Typed.Fork.kind,command,stack,fetched] at what
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [command,stack,fetched,Option.map_some,Option.getD_some] at what
        obtain ⟨plain,failed⟩ := direct what
        simp only [event,Raw.step,Raw.dispatch,stack,fetched,Raw.fetch,plain,
          Bool.false_and,Bool.false_eq_true,ite_false] at noFault
        by_cases out : s.spent + 1 > b.steps
        · exact False.elim (noFault .steps (by rw [if_pos out]; rfl))
        refine ⟨?_,Nat.le_of_not_lt out⟩
        cases bad : a.localStep.failed with
        | false => rfl
        | true =>
          have fault := failed (advise s a (command cur p y)) bad
          exact False.elim (noFault .leaf (by rw [if_neg out,fault]; rfl))

#print axioms funded
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
