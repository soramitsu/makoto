import HostMixedShutdownWorkerExitCapture

/-! Site 47 reaches the callback without consuming any additional
    search positions. Its latest completion takes 23 callback ticks. -/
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


namespace Exit
open EchoStart (cursor)
variable {ticks : Nat} {stop : Bool} {got sent : Int}

theorem inspected (ops : Code p body) (h : Layout p g body sp b x y w)
    (d : Child.Dispatch p g body z b duo x y q w) (words : Counts t got sent)
    (fit : typed p g t = true) (room : ticks+27 ≤ b.steps) (depth : 4 ≤ b.depth) :
    Continuous.inspect p b 0 (locked w x body t ticks) =
      some (ticket w x body t ticks got sent) := by
  let v := locked w x body t ticks
  have actor : v.ctrl.live.fid = 7 := rfl
  have shape : alignedService p g b v.ctrl v.data.host = true := h.during fit _ _
  have ran : run p g b 0 v.ctrl v.data.host = some (v.ctrl,v.data.host) :=
    if_pos shape
  obtain ⟨a,atSite⟩ := ops.lock
  have fetch : Raw.machine.fetch ⟨body.loop.body,16⟩ =
      some (⟨EchoLock.kind,47,a⟩,⟨body.loop.body,17⟩) := by
    simp only [Raw.machine,Raw.advance,atSite,Option.map_some]
  have charge : v.ctrl.ticks + 27 ≤ b.steps := room
  have one : v.ctrl.saved.length = 1 := by
    change w.ctrl.saved.length = 1
    obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    rw [ctrl]
    rfl
  have cap : EchoLock.capture p ⟨EchoLock.kind,47,a⟩
      (Buffer.handles (Buffer.update v v.ctrl v.data.host)) = some (requestAt got sent) :=
    captured ops d words a
  have atCursor : v.ctrl.live.stack =
      .block ⟨body.loop.body,16⟩ :: .loop body.loop.raw .body false :: body.outside := rfl
  change Continuous.inspect p b 0 v = _
  simp only [Continuous.inspect,h.point.receive.worker,actor,beq_self_eq_true,ops.recorder,
    ran,atCursor,fetch,charge,one,show 1+3 ≤ b.depth from depth,decide_true,Bool.and_true,
    guard,ite_true,Option.bind_eq_bind,Option.bind_some,pure,cap]
  rfl

theorem paid :
    Continuous.back (ticket w x body t ticks got sent) 23 = released w x body t ticks := by
  rfl

#print axioms inspected
#print axioms paid
end Exit
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
