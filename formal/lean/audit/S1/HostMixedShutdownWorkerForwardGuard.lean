import HostMixedShutdownWorkerForwardPassing

/-! A positive receive takes the empty arm. Its administrative pop
    consumes a search position and leaves the clock at tick 16. -/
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

theorem Layout.passGuard (h : Layout p g body sp b x y w) (eff : Passing p g sp w x y) :
    Segment p g b 6 (cursor w.ctrl.saved 11 (body.inside 4))
      (host w (testedInput x y)) (cursor w.ctrl.saved 16 (body.inside 9))
      (after w x (flag w x y)) := by
  have room := h.room
  have types := h.point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at types
  obtain ⟨_,callee,found,⟨op,_⟩,_⟩ := types
  have leaf := (HostDispatch.metadataIff.mp op).2.1
  obtain ⟨_,q0⟩ := field (j := 10) (k := .Let 10 EchoReceive.remaining) h.point (by decide : 0 < 9) rfl
  obtain ⟨_,q1⟩ := field (j := 11) (k := EchoReceive.kind) h.point (by decide : 1 < 9) rfl
  obtain ⟨_,q2⟩ := field (j := 12) (k := .Let 12 (.Use (.Copy 11))) h.point (by decide : 2 < 9) rfl
  obtain ⟨_,q3⟩ := field (j := 13) (k := .Let 13 EchoReceive.stop) h.point (by decide : 3 < 9) rfl
  obtain ⟨_,q4⟩ := field (j := 14) (k := .If (.Copy 13) [⟨.Break 0,15,sp⟩] [])
    h.point (by decide : 4 < 9) rfl
  let line := fun i => cursor w.ctrl.saved (11+i) (body.inside (4+i))
  let last := cursor w.ctrl.saved 16 (.block ⟨[],0⟩ :: body.inside 9)
  let done := after w x (flag w x y)
  have a : Segment p g b 1 (line 0) (host w (testedInput x y))
      (line 1) (host w (sized x y)) :=
    flat q0 (by decide) (by omega) (h.before h.types.test _ _) eff.first rfl
  have d : Segment p g b 1 (line 1) (host w (sized x y))
      (line 2) (middle w x (raw w x y)) :=
    flat q1 (by decide) (by omega) (h.before h.types.space _ _) eff.ask
      (by simp [Raw.plan,EchoReceive.kind,Raw.invoke,found,leaf])
  have e : Segment p g b 1 (line 2) (middle w x (raw w x y))
      (line 3) (middle w x (copy w x y)) :=
    flat q2 (by decide) (by omega) (h.during eff.typedRaw _ _) eff.keep rfl
  have compare : Segment p g b 1 (line 3) (middle w x (copy w x y))
      (line 4) done :=
    flat q3 (by decide) (by omega) (h.during eff.typedCopy _ _) eff.compare rfl
  have take : Segment p g b 1 (line 4) done last done :=
    instruction q4 (by decide) (by omega) (h.during eff.typedFlag _ _) eff.guard rfl ⟨rfl,rfl⟩
  have jump : Segment p g b 1 last done (cursor w.ctrl.saved 16 (body.inside 9)) done :=
    step (a := {}) (h.during eff.typedFlag _ _) (by change 16 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  exact a.chain (d.chain (e.chain (compare.chain (take.chain jump))))


#print axioms Layout.passGuard
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
