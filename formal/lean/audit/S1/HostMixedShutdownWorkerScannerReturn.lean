import HostMixedShutdownWorkerScannerClock

/-! Return to the suspended worker at the exact cursor after the call.
    Search and side data are preserved across the nested parser. -/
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


namespace Scan
open EchoFrameCall (headState awaitFrame checkOp frameOp)
open EchoStart (cursor)
variable {code : Raw.Block}

open Positive (pending)

def resumed (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (j : Nat) :=
  WorkerTurn.install w ⟨pending body inner,w.ctrl.saved,j⟩ (after w x (workerStore w x t))

theorem cost (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (frame : Func) (code : Raw.Block) (t : Store) (room : 27 ≤ b.steps) :
    7 + Raw.rank b (frameState w x body inner frame code t).active.ctrl ≤
      Raw.rank b (opened w body x t).ctrl := by
  change 7 + (10 * (b.steps-27) + (3 + (15 + (w.ctrl.saved.map Raw.bill).sum))) ≤
    10 * (b.steps-22) + (9 + (w.ctrl.saved.map Raw.bill).sum)
  omega

variable {j : Nat}

theorem relay
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (room : 27 ≤ b.steps)
    (entry : let r := (frameState w x body inner frame code t).active
      Segment p g b 7 (opened w body x t).ctrl (after w x t) r.ctrl r.data.host)
    (trace : let r := (frameState w x body inner frame code t).active
      let v := resumed w x body inner t j
      Nested.Trail p g b r.ctrl r.data.host v.ctrl v.data.host) :
    27 ≤ j ∧ j ≤ b.steps ∧
      ∃ n, Before p g b (7+n) (opened w body x t) (resumed w x body inner t j) := by
  dsimp only at entry trace
  have time := trace.inTime room
  obtain ⟨n,path,rank⟩ := trace.segment
  have enough := cost w x body inner frame code t room
  refine ⟨time.1,time.2,n,entry.chain path,point.worker.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  omega

#print axioms cost
#print axioms relay
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
