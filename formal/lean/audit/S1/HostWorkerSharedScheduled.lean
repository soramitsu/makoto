import HostWorkerSharedCounterAt

/-! The same listener policy dispatches the checked close and
    schedules the exact counter operation, including its continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {m : Mutex.Machine} {i level minimum slice : Nat} {r : Table}

theorem dispatched [Meaning] (h : Prefix p f g decl body b x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (depth : 1 < b.depth) (room : 20 ≤ b.steps)
    (no : (reply w x).status ≤ 0)
    (hit : receive p b q = some (true,closing w body x t)) (law : ListenerRules p b m) :
    let k := closing w body x t
    let op := EchoCounter.op .service (resume w body x t)
    m.dispatch k = .atomic 2 3 op ∧
    (Interrupt.driver p level minimum slice b m).dispatch k = .atomic 2 3 op := by
  intro k op
  obtain ⟨ran,_,free⟩ := atomicReady h worker sites tested pos waiter depth (by omega) no hit
  have cut := counterAt h.transferred law.code sites accepted room ran free
  have atPC := foundCounter sites room ran
  have held : k.aux = Child.rights duo.mu duo.atom := h.transferred.carried.held.2
  have origin : InWorker k :=
    ⟨rfl,by change (17 : Nat) ≠ 0;decide,by rw [held];rfl,by rw [held];rfl,by rw [held];rfl⟩
  have same : m.dispatch k = .atomic 2 3 op := by
    change locate p b k = some (.add 2) at atPC
    change Continuous.counter p b 2 k = some _ at cut
    rw [law.later k origin,Rounds.action,atPC]
    simp only [cut]
    rfl
  have clear : Listener.Positive.park p (Listener.Configured.time level minimum slice k) k = none := by
    cases parked : Listener.Positive.park p (Listener.Configured.time level minimum slice k) k with
    | none => rfl
    | some c =>
      have fid := (Interrupt.selected parked).1
      have := origin.actor
      omega
  refine ⟨same,?_⟩
  simp only [Interrupt.driver,Interrupt.action,clear,Option.isSome_none,Bool.false_eq_true,
    if_false,same,Signal.action]

#print axioms dispatched
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
