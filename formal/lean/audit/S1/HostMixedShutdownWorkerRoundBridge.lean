import HostMixedShutdownWorkerRoundOpened
import HostMixedShutdownWorkerRoundBranch
import HostMixedShutdownWorkerRoundCycle

/-! The advanced tape is used exactly once. Both reply branches
    start at the worker cursor reached by the preceding lock. -/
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


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


def later (w : Start) (x : Int) (t : Store) := update w (after w x t)

def reentry (w : Start) (x : Int) (body : EchoStart.Body) (s : Store) (tick : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved (tick+42) (body.inside 15)) (after w x s)

theorem endBridge (h : Layout p g body sp b x y (later w x t))
    (state : State p g x y t bs index n)
    (eff : ReadEffects p g sp (later w x t) x bs index t)
    (no : (response (later w x t) x bs index).status ≤ 0)
    (room : tick+54 ≤ b.steps) :
    Before p g b 6 (atRead w x body t tick)
      (Finish.start (later w x t) x body (flag (later w x t) x bs index t) (tick+37)) := by
  have part := (selected h state eff room).chain (endRead h eff no room)
  refine ⟨part,h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  change 6 + (10 * (b.steps - (tick+37)) + (3 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (tick+31)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

theorem stepBridge (h : Layout p g body sp b x y (later w x t))
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (state : State p g x y t bs index n)
    (eff : ReadEffects p g sp (later w x t) x bs index t)
    (done : Counted p g (later w x t) x bs index t)
    (reset : Reset p g (later w x t) x (got (later w x t) x bs index t))
    (yes : 0 < (response (later w x t) x bs index).status)
    (room : tick+54 ≤ b.steps) :
    Before p g b 12 (atRead w x body t tick)
      (reentry (later w x t) x body (EchoHandoff.initial (got (later w x t) x bs index t)) tick) := by
  have part := ((selected h state eff room).chain (pass h eff yes room)).chain
    (accumulate h point eff done reset room)
  refine ⟨part,h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  change 12 + (10 * (b.steps - (tick+42)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (tick+31)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

#print axioms endBridge
#print axioms stepBridge
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
