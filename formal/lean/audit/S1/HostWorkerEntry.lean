import HostWorkerTransparent

/-! A successful provision always establishes the worker invariant
    directly from the Core call into function 7. The argument values,
    worker tape and child slot are unrestricted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (provision provisioned)

theorem entered {w after : Raw.Window} {args : List Arg} {loc : Span} {c : Config}
    (found : Raw.machine.fetch w = some (⟨.Call none (.Fn 7) args [],0,loc⟩,after))
    (step : Raw.step Raw.machine p b {} ⟨⟨14,[.block w],false,false⟩,[],0⟩ =
      ⟨.call,.running,c⟩) : c.live.fid = 7 ∧ c.ticks = 1 ∧ 1 ≤ b.steps := by
  simp [Raw.step,Raw.dispatch,found,Raw.fetch,Raw.plan,Raw.invoke,Raw.stop] at step
  split at step
  · simp at step
  cases slot : p.fns[7]? with
  | none => simp [slot,Raw.act,Raw.stop] at step
  | some f =>
    cases body : f.body with
    | none => simp [slot,body,Raw.act] at step
    | some code =>
      simp [slot,body,Raw.act] at step
      split at step <;> simp at step
      cases step
      exact ⟨rfl,rfl,by omega⟩

theorem child (ok : Child.enter p b q = some v) : InWorker v ∧ v.ctrl.ticks = 1 ∧ 1 ≤ b.steps := by
  unfold Child.enter at ok
  split at ok <;> try contradiction
  rename_i w start
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨stmt,after⟩,fetch,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i matched
  cases matched
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i c step
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  rw [start] at step
  obtain ⟨fid,tick,paid⟩ := entered fetch step
  exact ⟨⟨fid,by change c.ticks ≠ 0; omega,rfl,rfl,rfl⟩,tick,paid⟩

theorem provisionedWorker (ok : provision p b q = some v) :
    InWorker v ∧ v.ctrl.ticks = 1 ∧ 1 ≤ b.steps :=
  child (provisioned ok).2

#print axioms entered
#print axioms child
#print axioms provisionedWorker

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
