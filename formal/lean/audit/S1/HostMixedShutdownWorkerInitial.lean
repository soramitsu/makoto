import HostMixedShutdownWorkerBlock
import HostMixedShutdownWorkerSlots

/-! Replay initialization from the activated closure. The four source
    instructions account for all memory, control and search updates. -/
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

open EchoStart (cursor array zero initBuffer usedZero roundsZero beginLoop)
open EchoReceive (Free)

theorem Layout.initialize (h : Layout p g body sp b x y w) :
    Segment p g b 4 w.ctrl w.data.host (cursor w.ctrl.saved 5 (body.top true))
      (host w (EchoStart.initialized x y)) := by
  let line := fun i => cursor w.ctrl.saved (1+i) [.block ⟨body.code,i⟩]
  have room := h.room
  have first := EchoStart.fresh x y
  have buf : Free (EchoStart.allocated x y) := first.put 4 (encodeOwners _)
  have used : Free (EchoStart.used x y) := buf.put 5 (EchoReceive.numberFree ..)
  have a : Segment p g b 1 (line 0) (host w (EchoStart.entry x y))
      (line 1) (host w (EchoStart.allocated x y)) :=
    flat (pc := 0) (k := .Let 4 array) (sp := body.arraySpan) rfl (by decide)
      (by omega) (h.before h.types.entryAt _ _)
      (EchoReceive.ordinary h.who rfl (initBuffer g first)) rfl
  have d : Segment p g b 1 (line 1) (host w (EchoStart.allocated x y))
      (line 2) (host w (EchoStart.used x y)) :=
    flat (pc := 1) (k := .Let 5 (zero .Usize)) (sp := body.usedSpan) rfl (by decide)
      (by omega) (h.before h.types.buffer _ _)
      (EchoReceive.ordinary h.who rfl (usedZero g buf)) rfl
  have e : Segment p g b 1 (line 2) (host w (EchoStart.used x y))
      (line 3) (host w (EchoStart.initialized x y)) :=
    flat (pc := 2) (k := .Let 6 (zero .U64)) (sp := body.roundsSpan) rfl (by decide)
      (by omega) (h.before h.types.length _ _)
      (EchoReceive.ordinary h.who rfl (roundsZero g used)) rfl
  have last : Segment p g b 1 (line 3) (host w (EchoStart.initialized x y))
      (cursor w.ctrl.saved 5 (body.top true)) (host w (EchoStart.initialized x y)) :=
    instruction (pc := 3) (k := body.loop.kind) (sp := body.loopSpan) rfl (by decide)
      (by omega) (h.before h.types.init _ _)
      (beginLoop h.who body.loop _) rfl ⟨rfl,rfl⟩
  have step := a.chain (d.chain (e.chain last))
  exact (show w.ctrl = line 0 from h.ctrl).symm ▸ h.first.symm ▸ step

#print axioms Layout.initialize
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
