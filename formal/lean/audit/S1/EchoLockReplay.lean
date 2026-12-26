import EchoLockContext

/-! Replay the choices from a successful callback under a suspended
    caller. The last transition is reported separately because Raw.run
    permits a switched task to resume when more advice is supplied. -/
namespace Makoto.S1.EchoLock
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Context

variable {C S A E : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n : Nat} {c : Raw.Config C} {m : Engine S A E}
  {s : S} {out : Raw.Full.Answer C S A}

def Unlock (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c end' : Raw.Config C) (choices : List Raw.Advice) : Prop :=
  ∃ before last final, choices = before ++ [last] ∧
    Raw.run cur p b c before = (.running,final) ∧
    let e := Raw.step cur p b last final
    e.status = .switched ∧ e.state = end'

theorem replay (up : Raw.Config C) (ran : drive cur m p f b n c s = .success out) :
    Unlock cur p (budget up b) (lift up c) (resume up out.state.ticks) out.choices := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i d did
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    · rename_i status result
      cases next : drive cur m p f b n (Raw.step cur p b d.advice c).state d.data with
      | rejected => rw [next] at ran; contradiction
      | success q =>
        rw [next] at ran
        cases ran
        obtain ⟨before,last,final,choices,path,unlock⟩ := ih next
        refine ⟨d.advice::before,last,final,?_,?_,unlock⟩
        · simp only [List.cons_append,choices]
        · rw [Raw.run,step]
          simp only [event,status,Raw.continuing,ite_true,path]
    · rename_i v status result
      split at ran <;> try contradiction
      cases ran
      refine ⟨[],d.advice,lift up c,rfl,rfl,?_⟩
      dsimp only
      rw [step]
      simp [event,status]

end Context

variable {p : Schema.Program} {stmt : Stmt} {next cur : Raw.Window}
  {s : Frame} {q : Request} {c : Cursor} {stack : Raw.Spine Raw.Window}
  {b : Raw.Budget} {n : Nat} {model : Model} {m : Machine} {pool after : Pool}
  {i t : Nat} {k : K} {old : V}

/-- The same callback execution supplies the published mutex contents,
    the shared-argument facts, the control choices and the unlock point.
    The active caller has already passed its optional pre-lock switch. -/
theorem synchronized (top : c.live.stack = .block cur :: stack)
    (found : Raw.machine.fetch cur = some (stmt,next)) (ok : capture p stmt s = some q)
    (cell : pool.cells.read q.id = some ⟨.mutex,2,old⟩) (valid : statsValue old = true)
    (ran : Tasks.Fire m pool i t (request model p b n stmt s k) (.running after)) :
    let up := suspended c next stack
    let total := Context.budget up b
    ∃ new result o code, after = publish pool i t s k q.id new ∧
      after.cells.read q.id = some ⟨.mutex,2,new⟩ ∧ Evidence p b n q old new result o ∧
      Raw.step Raw.machine p total {} c = ⟨.call,.running,child up code⟩ ∧
      Context.Unlock Raw.machine p total (child up code)
        (Context.resume up o.state.ticks) o.choices := by
  let up := suspended c next stack
  let total := Context.budget up b
  obtain ⟨new,result,o,commit,now,proof⟩ := published ok cell valid ran
  obtain ⟨f,entry,init,⟨depth,_,begin',_,_⟩,did⟩ := Calls.opened proof.execution
  have room : c.ticks < total.steps := by simp [total,Context.budget,up,suspended]; omega
  have space : c.saved.length + 1 < total.depth := by
    simp [total,Context.budget,up,suspended,depth]
  obtain ⟨code,called,transfer⟩ := acquire ok top found room space
  rw [called] at begin'
  cases begin'
  exact ⟨new,result,o,code,commit,now,proof,transfer,Context.replay up did⟩

end Makoto.S1.EchoLock
