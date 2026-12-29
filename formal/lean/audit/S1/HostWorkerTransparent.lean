import HostWorkerResume

/-! The retry listener cannot claim a worker, even if an arbitrary
    worker continuation looks like a shared-copy instruction. Launch
    additionally checks the parent frame. No per-step site test remains. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {minimum slice k : Nat}

theorem noLaunch (other : q.ctrl.live.fid ≠ 10) (p : Schema.Program) (b : Raw.Budget) :
    Cycle.launch p b q = none := by
  cases ok : Cycle.launch p b q with
  | none => rfl
  | some answer =>
    obtain ⟨s,u,c⟩ := answer
    have atCopy := (Cycle.launched ok).start
    simp only [Cycle.atCopy,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at atCopy
    simp [atLoop,other] at atCopy

theorem noListener (other : q.ctrl.live.fid ≠ 10) (p : Schema.Program) (k n s : Nat) (m : Mutex.Machine) :
    (Listener.listener p k n s m).dispatch q = m.dispatch q := by
  have miss : Listener.sample p k q = none := by
    cases hit : Listener.sample p k q with
    | none => rfl
    | some answer =>
      obtain ⟨again,y,x⟩ := answer
      have yes := (Listener.sampled hit).start
      simp [Listener.ready,other] at yes
  rw [Listener.listener,Listener.original q (.inr miss)]
  simp [Listener.offer,noLaunch other]

theorem InWorker.selected (run : InWorker q) (code : layout p = true)
    (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    (Clock.checkedMachine p a worker).dispatch q = Rounds.action p worker q := by
  have no := noNew code run.actor a.budget
  have empty : (q.aux 1).isNone = false := by simp [← Option.not_isSome,run.held]
  have skip : Cycle.extra p a.budget q = none := by simp [Cycle.extra,empty,guard]
  have pass : Growth.admission p q = none := by simp [Growth.admission,run.actor,guard]
  have proceed : Relay.Entry.Socket.action p a.oracle worker q = Rounds.action p worker q := by
    simp [Relay.Entry.Socket.action,run.entered,run.held]
  have more : Relay.Entry.Socket.action p a.oracle worker q ≠ .fault .limit :=
    fun eq => localAction p worker q (proceed.symm.trans eq)
  simp only [Clock.checkedMachine,Constructor.machine,Constructor.driver,no.1,
    Constructor.fallback,no.2,Clock.unchanged (show q.ctrl.live.fid ≠ 10 by rw [run.actor];decide),
    Dispatch.Rules.Levels.Rounds.workerTail,Echo.choices,run.left,run.right,Option.isSome_none,
    Bool.false_eq_true,ite_false,Growth.connected,pass,Dispatch.Rules.Levels.Rounds.service,
    run.held,show (q.ctrl.ticks == 0) = false by simp [run.entered],Bool.and_false,Cycle.still skip]
  exact (Again.same more).trans proceed

theorem InWorker.transparent (run : InWorker q) (code : layout p = true)
    (a : HostBox.Request emptyObs) (minimum slice : Nat) (worker : Raw.Budget)
    (k : Nat) (o : Heap.Oracle) :
    (service p a minimum slice worker k o).dispatch q = Rounds.action p worker q := by
  have no := noNew code run.actor (recap a k).budget
  have chosen : (Clock.renew p a minimum slice worker).dispatch q = Rounds.action p worker q :=
    run.selected code (recap a (Clock.allowedUntil minimum slice q)) worker
  simp only [service,Constructor.machine,Constructor.driver,Constructor.fallback,
    no.1,no.2,noListener (show q.ctrl.live.fid ≠ 10 by rw [run.actor];decide),chosen]

#print axioms noLaunch
#print axioms noListener
#print axioms InWorker.selected
#print axioms InWorker.transparent

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
