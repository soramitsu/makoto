import HostMixedShutdownWorkerInitial

/-! Account for entering the loop, the tested Boolean, removal of
    the exhausted head block, and the live branch into its body. -/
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

open EchoStart (cursor)

def guardedAt (w : Start) (x y : Int) :=
  host w (EchoStart.guarded (EchoStart.initialized x y) 0)

theorem Layout.loop (h : Layout p g body sp b x y w) :
    Segment p g b 4 (cursor w.ctrl.saved 5 (body.top true))
      (host w (EchoStart.initialized x y)) (cursor w.ctrl.saved 7 (body.inside 0))
      (guardedAt w x y) := by
  let tail := Raw.Cont.loop body.loop.raw .head false :: body.outside
  let test := cursor w.ctrl.saved 6 (.block ⟨body.loop.head,0⟩ :: tail)
  let endAt := cursor w.ctrl.saved 7 (.block ⟨body.loop.head,1⟩ :: tail)
  let used := cursor w.ctrl.saved 7 tail
  let start := host w (EchoStart.initialized x y)
  have room := h.room
  have ready := (EchoStart.startup (w := w.data.host.world) (rs := w.data.host.tape)
    h.who h.range y body.loop).2
  obtain ⟨check,branch,_⟩ := EchoStart.head (w := w.data.host.world) (rs := w.data.host.tape)
    h.who ready
  have a : Segment p g b 1 (cursor w.ctrl.saved 5 (body.top true)) start test start := by
    apply step (a := {}) (h.before h.types.init _ _) (by change 5 < b.steps;omega)
      (by change 3 < (47 : Nat);decide) rfl
    simp only [Raw.step,Raw.dispatch,EchoStart.Body.top,cursor,Raw.phaseStep,
      Nat.not_lt_of_ge (by omega : 6 ≤ b.steps),ite_false]
    exact ⟨rfl,rfl⟩
  have d : Segment p g b 1 test start endAt (guardedAt w x y) :=
    flat (pc := 4) (k := .Let 7 EchoStart.check) (sp := body.loop.headSpan) rfl (by decide)
      (by omega) (h.before h.types.init _ _) check rfl
  have e : Segment p g b 1 endAt (guardedAt w x y) used (guardedAt w x y) :=
    step (a := {}) (h.before h.types.gate _ _) (by change 7 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  have last : Segment p g b 1 used (guardedAt w x y)
      (cursor w.ctrl.saved 7 (body.inside 0)) (guardedAt w x y) :=
    step (a := {condition := true}) (h.before h.types.gate _ _) (by change 7 < b.steps;omega)
      (by change 3 < (47 : Nat);decide) branch ⟨rfl,rfl⟩
  exact a.chain (d.chain (e.chain last))

#print axioms Layout.loop
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
