import HostMixedShutdownWorkerLocate

/-! At the actual activated worker, the first receive stopping with
    EOF or a host error leads directly to an atomic counter request.
    The word returned by that atomic request remains arbitrary. -/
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

variable {driver : Mutex.Machine}

theorem countAt (h : Layout p g body sp b x y w)
    (journey : Segment p g b 19 w.ctrl w.data.host (closing w body x t).ctrl (after w x t))
    (ran : run p g b 2 (closing w body x t).ctrl (after w x t) =
      some (beforeFetch w body,closed w x t)) :
    Continuous.counter p b 21 w = Continuous.counter p b 2 (closing w body x t) := by
  have all := journey.steps _ _ _ ran
  have start : w.ctrl.live.fid = 7 := by rw [h.ctrl];rfl
  have right : run p g b 2 (closing w body x t).ctrl (closing w body x t).data.host =
      some (beforeFetch w body,closed w x t) := ran
  change run p g b 21 w.ctrl w.data.host = _ at all
  simp only [Continuous.counter,h.point.receive.worker,Option.bind_eq_bind,Option.bind_some,
    start,all,right]
  rfl

theorem dispatch [Meaning] (h : Prefix p f g decl body b x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (depth : 1 < b.depth) (room : 20 ≤ b.steps)
    (no : (reply w x).status ≤ 0)
    (hit : receive p b q = some (true,closing w body x t))
    (law : ListenerRules p b driver) :
    locate p b w = some (.add 21) ∧
    driver.dispatch w = .atomic 2 3 (EchoCounter.op .service (resume w body x t)) := by
  have base := layout h.transferred point.worker bundle depth room
  have path := fromActivation h.transferred point base tested pos waiter no hit
  obtain ⟨ran,_,free⟩ := atomicReady h point.worker bundle tested pos waiter depth
    (by omega) no hit
  have cut := (countAt base path ran).trans
    (counterAt h.transferred law.code bundle accepted room ran free)
  have atPC := locateAt base path (foundCounter bundle room ran)
  have held := h.transferred.carried.held.2
  have origin : InWorker w :=
    ⟨by rw [base.ctrl];rfl,by rw [base.ctrl];exact Nat.succ_ne_zero _,
      by rw [held];rfl,by rw [held];rfl,by rw [held];rfl⟩
  refine ⟨atPC,?_⟩
  rw [law.later w origin,Rounds.action,atPC]
  simp only [cut]
  rfl

#print axioms countAt
#print axioms dispatch
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
