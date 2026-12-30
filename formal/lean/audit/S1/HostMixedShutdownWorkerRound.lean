import HostMixedShutdownWorkerGuard

/-! The first iteration increments the loop counter and leaves the
    zero-length buffer ready for a receive. Count the empty branch
    block separately when it is removed. -/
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

open EchoStart (cursor bumped)
open EchoReceive (Free)

theorem Layout.ready (h : Layout p g body sp b x y w) :
    EchoReceive.InputsOK (testedInput x y) x (EchoStart.bytes 4096) 0 := by
  have ready := (EchoStart.startup (w := w.data.host.world) (rs := w.data.host.tape)
    h.who h.range y body.loop).2
  exact (EchoStart.enter (w := w.data.host.world) (rs := w.data.host.tape)
    h.who h.point.writable ready (by decide) body.loop.breakSpan).2.1.toInputsOK

theorem Layout.round (h : Layout p g body sp b x y w) :
    Segment p g b 5 (cursor w.ctrl.saved 7 (body.inside 0))
      (guardedAt w x y) (cursor w.ctrl.saved 11 (body.inside 4))
      (host w (testedInput x y)) := by
  let s := EchoStart.initialized x y
  let line := fun i => cursor w.ctrl.saved (7+i) (body.inside i)
  let slow := cursor w.ctrl.saved 11 (.block ⟨[],0⟩ :: body.inside 4)
  have room := h.room
  have ready := (EchoStart.startup (w := w.data.host.world) (rs := w.data.host.tape)
    h.who h.range y body.loop).2
  have h7 : Free (EchoStart.guarded s 0) := ready.toFree.put 7 (EchoReceive.bitFree _)
  have h8 : Free (bumped s 0) := h7.put 8 (EchoReceive.numberFree ..)
  have h6 : Free (EchoStart.counted s 0) := h8.put 6 (EchoReceive.numberFree ..)
  have a : Segment p g b 1 (line 0) (guardedAt w x y)
      (line 1) (host w (bumped s 0)) :=
    flat (pc := 5) (k := .Let 8 EchoStart.addOne) (sp := body.loop.incSpan) rfl (by decide)
      (by omega) (h.before h.types.gate _ _)
      (EchoReceive.ordinary h.who rfl (EchoStart.increment (n := 0) g h7 rfl (by decide))) rfl
  have d : Segment p g b 1 (line 1) (host w (bumped s 0))
      (line 2) (host w (EchoStart.counted s 0)) :=
    flat (pc := 6) (k := .Assign ⟨6,[]⟩ (.Copy 8)) (sp := body.loop.assignSpan) rfl (by decide)
      (by omega) (h.before h.types.inc _ _)
      (EchoStart.assignRounds (n := 1) h.who h.point.writable h8 rfl) rfl
  have e : Segment p g b 1 (line 2) (host w (EchoStart.counted s 0))
      (line 3) (host w (testedInput x y)) :=
    flat (pc := 7) (k := .Let 9 EchoStart.full) (sp := body.loop.checkSpan) rfl (by decide)
      (by omega) (h.before h.types.count _ _)
      (EchoReceive.ordinary h.who rfl (EchoStart.filled (u := 0) g h6 rfl)) rfl
  have next : Segment p g b 1 (line 3) (host w (testedInput x y))
      slow (host w (testedInput x y)) :=
    instruction (pc := 8) (k := EchoStart.test body.loop.breakSpan) (sp := body.loop.ifSpan)
      rfl (by decide) (by omega) (h.before h.types.test _ _)
      (EchoReceive.ordinary h.who rfl (EchoStart.branchBit (s := testedInput x y)
        (b := false) g rfl body.loop.breakSpan)) rfl ⟨rfl,rfl⟩
  have last : Segment p g b 1 slow (host w (testedInput x y))
      (line 4) (host w (testedInput x y)) :=
    step (a := {}) (h.before h.types.test _ _) (by change 11 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  exact a.chain (d.chain (e.chain (next.chain last)))

#print axioms Layout.ready
#print axioms Layout.round
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
