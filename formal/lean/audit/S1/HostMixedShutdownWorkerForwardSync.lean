import HostMixedShutdownWorkerForwardSpan

/-! Reconcile the service and continuous executions at the frame
    scanner. Twenty-five search positions cover ticks 1 through 22. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


variable [Meaning]

theorem openedAt (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Layout p g body sp b x y w)
    (trace : EchoReceive.Trace p (EchoHandoff.path sp) (host w (testedInput x y)) (after w x t))
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 22 ≤ b.steps)
    (yes : 0 < (reply w x).status) :
    receive p b q = some (false,opened w body x t) := by
  obtain ⟨ready,input⟩ := enter call point.worker pos waiter (by omega)
  obtain ⟨first,_⟩ := EchoStart.enter (w := w.data.host.world) (rs := w.data.host.tape)
    h.who point.worker.writable input (by decide) body.loop.breakSpan
  have control := point.control (fuel := b) (ticks := 11) w.ctrl.saved room
  have done : decide ((reply (prior w body x y) x).status ≤ 0) = false :=
    decide_eq_false (Int.not_le.mpr yes)
  have actual : WorkerTurn.perform p _ (prior w body x y).data.host =
      some (after w x t) := WorkerTurn.runs (EchoStart.follow first trace)
  simp only [receive,ready,Option.bind_eq_bind,Option.bind_some,done,Bool.false_eq_true,if_false,actual]
  change (do
    let c ← EchoStart.run p b (List.replicate 12 {}) (EchoStart.cursor w.ctrl.saved 11 (body.inside 4))
    return (false,WorkerTurn.install (prior w body x y) c (after w x t))) = _
  rw [control]
  rfl

#print axioms openedAt
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
