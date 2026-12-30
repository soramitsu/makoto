import HostWorkerLayout

/-! The callback and atomic continuations stay in function 7.
    Both keep the three worker slot conditions and the rest of the
    auxiliary frame, regardless of the observed cell contents. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

structure InWorker (q : Start) : Prop where
  actor : q.ctrl.live.fid = 7
  entered : q.ctrl.ticks ≠ 0
  held : (q.aux 1).isSome = true
  left : q.aux 9 = none
  right : q.aux 14 = none

theorem InWorker.resume (run : InWorker q) (actor : v.ctrl.live.fid = 7)
    (entered : v.ctrl.ticks ≠ 0) (held : v.aux = q.aux) : InWorker v :=
  ⟨actor,entered,by rw [held];exact run.held,by rw [held];exact run.left,
    by rw [held];exact run.right⟩

theorem lockResume {d : Lock} (run : InWorker q)
    (ok : inspect p b n q = some d) (fee : Nat) : InWorker (back d fee) := by
  have h := reached ok
  obtain ⟨_,_,_,_,_,_,_,_,parent⟩ := h.site
  apply run.resume (v := back d fee) _ _ h.held
  · change d.parent.live.fid = 7
    rw [parent]
    exact h.arrived
  change d.parent.ticks + fee ≠ 0
  rw [h.clock]
  omega

theorem beforeCounter {d : Counter} (ok : counter p b n q = some d) :
    d.before.ctrl.live.fid = 7 ∧ d.before.aux = q.aux := by
  simp only [counter,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,_,go⟩ := ok
  split at go <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at go
  obtain ⟨_,_,_,done⟩ := go
  split at done <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,beq_iff_eq] at done
  obtain ⟨_,_,_,_,⟨⟨⟨actor,_⟩,_⟩,_⟩,done⟩ := done
  split at done <;> try contradiction
  split at done <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at done
  obtain ⟨_,_,rfl⟩ := done
  exact ⟨actor,rfl⟩

theorem counterResume {d : Counter} (code : layout p = true)
    (run : InWorker q) (ok : counter p b n q = some d) (old : Raw.Full.Value) :
    InWorker (d.k 35 old) := by
  obtain ⟨actor,held⟩ := beforeCounter ok
  obtain ⟨_,_,_,_,_,stmt,_,_,_,top,fetch,serviceAt,_,_,_,after,time,limit⟩ := located ok
  obtain ⟨f,slot,body⟩ := atomicDecl code
  have room : d.before.ctrl.ticks < b.steps := by omega
  apply run.resume (v := d.k 35 old) _ _ held
  · change d.after.live.fid = 7
    rw [after]
    unfold EchoCounter.recognize at serviceAt
    split at serviceAt <;> try contradiction
    simp [Static.fetched' top fetch room (adv := {}) rfl,Raw.plan,Raw.invoke,slot,body,Raw.act,actor]
  change d.after.ticks ≠ 0
  omega

theorem stable (code : layout p = true) (run : InWorker q)
    (fire : Tasks.Fire m r i tag (Rounds.action p b q) (.running t))
    (active : t.tasks.read i = some (.live tag v)) : InWorker v := by
  unfold Rounds.action at fire
  split at fire
  · unfold dispatch at fire
    split at fire
    · rename_i d found
      cases fire with
      | withLock _ _ =>
        simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put] at active
        subst v
        exact lockResume run found _
    cases fire
  · split at fire
    · rename_i d found
      cases fire with
      | @atomic _ _ _ old _ =>
        simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put] at active
        subst v
        exact counterResume code run found old
    cases fire
  · split at fire <;> cases fire
    simp [Tasks.Table.put] at active
  cases fire

#print axioms InWorker.resume
#print axioms lockResume
#print axioms beforeCounter
#print axioms counterResume
#print axioms stable

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
