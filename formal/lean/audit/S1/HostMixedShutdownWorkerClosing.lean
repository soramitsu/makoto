import HostMixedShutdownWorkerBreak

/-! Identify the continuous closing state with the result of the
    separately checked entry and receive. Nineteen search positions
    lead from tick 1 to tick 17, including three administrative moves. -/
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

theorem closedAt [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Layout p g body sp b x y w) (eff : Effects p g sp w x y)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (no : (reply w x).status ≤ 0) :
    receive p b q = some (true,closing w body x (flag w x y)) := by
  have room := h.room
  obtain ⟨ready,input⟩ := enter call point.worker pos waiter (by omega)
  obtain ⟨first,_⟩ := EchoStart.enter (w := w.data.host.world) (rs := w.data.host.tape)
    h.who point.worker.writable input (by decide) body.loop.breakSpan
  have control := point.exitControl (fuel := b) (ticks := 11) w.ctrl.saved (by omega)
  have done : decide ((reply (prior w body x y) x).status ≤ 0) = true := decide_eq_true no
  have actual : WorkerTurn.perform p _ (prior w body x y).data.host =
      some (after w x (flag w x y)) := WorkerTurn.runs (EchoStart.follow first eff.trace)
  simp only [receive,ready,Option.bind_eq_bind,Option.bind_some,done,if_true,actual]
  change (do
    let a ← EchoStart.run p b ((EchoReceive.path sp true).map fun (x : Nat × StmtKind × Raw.Advice) => x.2.2)
      (EchoStart.cursor w.ctrl.saved 11 (body.inside 4))
    return (true,WorkerTurn.install (prior w body x y) a (after w x (flag w x y)))) = _
  rw [control]
  rfl

theorem fromActivation [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Layout p g body sp b x y w) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (no : (reply w x).status ≤ 0)
    (hit : receive p b q = some (true,closing w body x t)) :
    Segment p g b 19 w.ctrl w.data.host (closing w body x t).ctrl (after w x t) := by
  have effects := h.effects tested no
  have eq := closedAt call point h effects pos waiter no
  have same := (Prod.mk.inj (Option.some.inj (eq.symm.trans hit))).2
  have ext := congrArg (fun v : Start => v.data.host) same
  change after w x (flag w x y) = after w x t at ext
  rw [← ext]
  exact h.initialize.chain (h.loop.chain (h.round.chain (h.leave effects)))

#print axioms closedAt
#print axioms fromActivation
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
