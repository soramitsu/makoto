import HostMixedShutdownWorkerExitLocal

/-! With the stop bit set, leave the receive loop by the actual
    break. Otherwise pop both exhausted blocks and revisit the loop. -/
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

theorem leave (ops : Code p body) (h : Layout p g body sp b x y w)
    (fit : typed p g t = true) (flag : t.locals[18]? = some (bit true))
    (room : ticks+27 ≤ b.steps) :
    Segment p g b 2 (released w x body t ticks).ctrl (after w x t)
      (outside w x body t ticks).ctrl (after w x t) := by
  obtain ⟨_,a,atSite⟩ := ops.branch
  let branch := cursor w.ctrl.saved (ticks+25) (.block ⟨EchoExit.jump a,0⟩ :: body.inside 18)
  let mem := after w x t
  have test : Segment p g b 1 (released w x body t ticks).ctrl mem branch mem :=
    instruction atSite (by decide) (by omega) (h.during fit _ _)
      (EchoReceive.ordinary h.who rfl (EchoExit.testStep g a flag)) rfl ⟨rfl,rfl⟩
  have jump : Segment p g b 1 branch mem (outside w x body t ticks).ctrl mem :=
    instruction (pc := 49) (sp := a) (k := .Break 0) rfl (by decide) (by omega)
      (h.during fit _ _) (EchoReceive.ordinary h.who rfl
        (show Raw.Full.perform g t (.Break 0) = .ok {data := t} from rfl)) rfl ⟨rfl,rfl⟩
  exact test.chain jump

theorem again (ops : Code p body) (h : Layout p g body sp b x y w)
    (fit : typed p g t = true) (flag : t.locals[18]? = some (bit false))
    (room : ticks+27 ≤ b.steps) :
    Segment p g b 4 (released w x body t ticks).ctrl (after w x t)
      (nextRound w x body t ticks).ctrl (after w x t) := by
  obtain ⟨_,a,atSite⟩ := ops.branch
  let branch := cursor w.ctrl.saved (ticks+25) (.block ⟨[],0⟩ :: body.inside 18)
  let mem := after w x t
  have test : Segment p g b 1 (released w x body t ticks).ctrl mem branch mem :=
    instruction atSite (by decide) (by omega) (h.during fit _ _)
      (EchoReceive.ordinary h.who rfl (EchoExit.testStep g a flag)) rfl ⟨rfl,rfl⟩
  let finish := cursor w.ctrl.saved (ticks+25) (body.inside 18)
  let past := cursor w.ctrl.saved (ticks+25) (.loop body.loop.raw .body false :: body.outside)
  have pop : Segment p g b 1 branch mem finish mem :=
    step (a := {}) (h.during fit _ _) (by change ticks+25 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  have done : Segment p g b 1 finish mem past mem := by
    apply step (a := {}) (h.during fit _ _) (by change ticks+25 < b.steps;omega)
    · simp only [cursor,EchoStart.Body.inside,Raw.Full.place,Raw.machine,Raw.advance,ops.done]
      exact (by decide : 0 < (47 : Nat))
    · simp only [cursor,EchoStart.Body.inside,effectAt,Raw.machine,Raw.advance,ops.done]
      rfl
    simp only [cursor,EchoStart.Body.inside,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,ops.done]
    exact ⟨rfl,rfl⟩
  have repeatLoop : Segment p g b 1 past mem (nextRound w x body t ticks).ctrl mem :=
    step (a := {}) (h.during fit _ _) (by change ticks+25 < b.steps;omega)
      (by change 3 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  exact test.chain (pop.chain (done.chain repeatLoop))

#print axioms leave
#print axioms again
end Exit
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
