import HostMixedShutdownWorkerForwardSpan

/-! The loop bookkeeping at the scanner costs six more potential
    units. The twenty-one ticks before it cover the full search offset. -/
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


theorem toOpened (h : Layout p g body sp b x y w)
    (room : 22 ≤ b.steps)
    (path : Segment p g b 25 w.ctrl w.data.host (opened w body x t).ctrl (after w x t)) :
    Before p g b 25 w (opened w body x t) := by
  refine ⟨path,h.point.receive.worker,?_,rfl,fun c m => rfl,?_⟩
  · change w.ctrl.live.fid = 7
    rw [h.ctrl]
    rfl
  let a := opened w body x t
  have start : w.ctrl.ticks = 1 := by rw [h.ctrl];rfl
  have more : Raw.charge a.ctrl = 6 + Raw.charge w.ctrl := by
    unfold Raw.charge
    have bill : Raw.bill w.ctrl.live = 3 := by rw [h.ctrl];rfl
    rw [bill,show Raw.bill a.ctrl.live = 9 from rfl,
      show a.ctrl.saved = w.ctrl.saved from rfl]
    omega
  change 25 + (Raw.rank b a.ctrl + 1) ≤ _
  rw [Raw.rank,Raw.rank,start,more,show a.ctrl.ticks = 22 from rfl]
  omega

#print axioms toOpened
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
