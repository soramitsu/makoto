import HostLoopLive

/-! A checked loop budget is uniform in the starting values, host
    observation function and reply stream. The statement bound here
    is a natural number in the semantics. -/
namespace Makoto.S1.HostLive.StaticFlow.Repeat
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {i : Nat} {code : Block} {rows : List Obligation}
  {obs : Machine.Obs}

def questions (p : Schema.Program) (i : Nat) : Option (Block × List Obligation) := do
  guard (selection p [i])
  let f ← p.fns[i]?
  let code ← f.body
  guard (!f.mayDiverge)
  guard (supported p f code)
  guard (Ceiling.scan p 96 0 code)
  guard (Goal.goals p f).isNone
  let rows ← HostQuestions.walk p f none
  return (code,rows.mergeSort Obligation.before)

def Correct [Meaning] (p : Schema.Program) (i bound : Nat) (obs : Machine.Obs) :=
  ∀ f, p.fns[i]? = some f → ∀ args, Static.Admissible p f args → Goal.Requires p f args →
    ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
      (limit = false → bound ≤ b.steps ∧ 10 * bound + 4 ≤ fuel) →
      satisfies p i args input obs w b fuel limit (source args)

theorem allGoalsCorrect [Meaning] {bs : List UInt8} (read : decodeAll bs = some p)
    (ok : questions p i = some (code,rows))
    (agree : HostQuestions.Fixed.Agrees p obs) (proofs : Wrapper.AllGoals p rows) :
    (∀ q, Represents bs q ↔ q = p) ∧
    (∃ f, p.fns[i]? = some f ∧ f.body = some code ∧ HostQuestions.goals p f = some rows) ∧
    Correct p i (duration code + 1) obs := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.not_eq_true',
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,selected,f,idx,_,body,_,finite,_,shape,_,scan,_,refused,terms,gen,rfl,rfl⟩ := ok
  have valid : ∀ g ∈ terms, g.Valid p :=
    fun g inside => proofs g ((List.mergeSort_perm _ _).mem_iff.mpr inside)
  refine ⟨uniqueAt read,⟨f,idx,body,by simp [HostQuestions.goals,refused,gen]⟩,?_⟩
  intro caller found args typed pre input w b depth limit fuel time
  rw [idx] at found
  cases found
  have start := fun s (prep : Calls.prepare p f args = some s) =>
    Wrapper.initialPending gen body valid typed pre prep
  apply functionIff.mp
  apply condition selected (List.mem_singleton_self _) idx body typed depth
    (checks selected idx finite agree shape start limit)
  exact fun total => ⟨⟨96,larger (Nat.zero_le _) scan⟩,time total⟩

#print axioms allGoalsCorrect
end Makoto.S1.HostLive.StaticFlow.Repeat
