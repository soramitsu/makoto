import HostMixedShutdownWorkerRoundRead

/-! Use the current receive reply to choose between leaving the
    socket loop and accumulating a positive read. -/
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


def takeAt (sp : Span) (body : EchoStart.Body) (status : Int) :=
  .block (⟨if status ≤ 0 then [⟨.Break 0,15,sp⟩] else [],0⟩ : Raw.Window) :: body.inside 9

theorem selected (h : Layout p g body sp b x y w) (state : State p g x y t bs index n)
    (eff : ReadEffects p g sp w x bs index t) (room : tick+54 ≤ b.steps) :
    Segment p g b 5 (cursor w.ctrl.saved (tick+31) (body.inside 4))
      (host w t) (cursor w.ctrl.saved (tick+36)
        (takeAt sp body (response w x bs index).status)) (after w x (flag w x bs index t)) := by
  let status := (response w x bs index).status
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
  let line := fun i => cursor w.ctrl.saved (tick+31+i) (body.inside (4+i))
  let last := cursor w.ctrl.saved (tick+36) (takeAt sp body status)
  let done := after w x (flag w x bs index t)
  have a : Segment p g b 1 (line 0) (host w t)
      (line 1) (host w (EchoReceive.space t index)) :=
    flat q0 (by decide) (by omega) (h.before state.fit _ _) eff.first rfl
  have d : Segment p g b 1 (line 1) (host w (EchoReceive.space t index))
      (line 2) (middle w x (raw w x bs index t)) :=
    flat q1 (by decide) (by omega) (h.before eff.sized _ _) eff.ask
      (by simp [Raw.plan,EchoReceive.kind,Raw.invoke,found,leaf])
  have e : Segment p g b 1 (line 2) (middle w x (raw w x bs index t))
      (line 3) (middle w x (copy w x bs index t)) :=
    flat q2 (by decide) (by omega) (h.during eff.typedRaw _ _) eff.keep rfl
  have compare : Segment p g b 1 (line 3) (middle w x (copy w x bs index t))
      (line 4) done :=
    flat q3 (by decide) (by omega) (h.during eff.typedCopy _ _) eff.compare rfl
  have take : Segment p g b 1 (line 4) done last done := by
    refine instruction q4 (by decide) (by omega) (h.during eff.typedFlag _ _) eff.guard rfl ?_
    by_cases no : (response w x bs index).status ≤ 0
    · unfold takeAt status
      rw [decide_eq_true no,if_pos no]
      exact ⟨rfl,rfl⟩
    unfold takeAt status
    rw [decide_eq_false no,if_neg no]
    exact ⟨rfl,rfl⟩
  exact a.chain (d.chain (e.chain (compare.chain take)))

theorem endRead (h : Layout p g body sp b x y w) (eff : ReadEffects p g sp w x bs index t)
    (no : (response w x bs index).status ≤ 0) (room : tick+54 ≤ b.steps) :
    Segment p g b 1 (cursor w.ctrl.saved (tick+36)
      (takeAt sp body (response w x bs index).status)) (after w x (flag w x bs index t))
      (cursor w.ctrl.saved (tick+37) body.outside) (after w x (flag w x bs index t)) := by
  rw [takeAt,if_pos no]
  exact instruction (pc := 15) (sp := sp) (k := .Break 0)
    rfl (by decide) (by omega) (h.during eff.typedFlag _ _)
    (EchoReceive.ordinary h.who rfl (show Raw.Full.perform g (flag w x bs index t)
      (.Break 0) = .ok {data := flag w x bs index t} from rfl)) rfl ⟨rfl,rfl⟩

theorem pass (h : Layout p g body sp b x y w) (eff : ReadEffects p g sp w x bs index t)
    (yes : 0 < (response w x bs index).status) (room : tick+54 ≤ b.steps) :
    Segment p g b 1 (cursor w.ctrl.saved (tick+36)
      (takeAt sp body (response w x bs index).status)) (after w x (flag w x bs index t))
      (cursor w.ctrl.saved (tick+36) (body.inside 9)) (after w x (flag w x bs index t)) := by
  rw [takeAt,if_neg (Int.not_le.mpr yes)]
  exact step (a := {}) (h.during eff.typedFlag _ _) (by change tick+36 < b.steps;omega)
    (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩

#print axioms selected
#print axioms endRead
#print axioms pass
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
