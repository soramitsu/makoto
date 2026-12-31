import HostMixedShutdownWorkerRoundReply
import HostMixedShutdownWorkerRoundSum

/-! Copy the counts from the latest actual reply and clear the send
    accumulator and stop flag before entering the next drain loop. -/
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


theorem accumulate (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (eff : ReadEffects p g sp w x bs index t) (done : Counted p g w x bs index t)
    (reset : Reset p g w x (got w x bs index t))
    (room : tick+54 ≤ b.steps) :
    Segment p g b 6 (cursor w.ctrl.saved (tick+36) (body.inside 9))
      (middle w x (flag w x bs index t)) (cursor w.ctrl.saved (tick+42) (body.inside 15))
      (after w x (EchoHandoff.initial (got w x bs index t))) := by
  obtain ⟨_,q0⟩ := extraField (j := 16) (k := .Let 14 (.Cast (.Copy 12) .Usize false))
    point (by decide : 5 < 11) rfl
  obtain ⟨_,q1⟩ := extraField (j := 17) (k := .Let 15 EchoReceive.total)
    point (by decide : 6 < 11) rfl
  obtain ⟨_,q2⟩ := extraField (j := 18) (k := .Assign ⟨5,[]⟩ (.Copy 15))
    point (by decide : 7 < 11) rfl
  obtain ⟨_,q3⟩ := extraField (j := 19) (k := .Let 16 (.Cast (.Copy 12) .U64 false))
    point (by decide : 8 < 11) rfl
  obtain ⟨_,q4⟩ := extraField (j := 20) (k := .Let 17 (EchoStart.zero .U64))
    point (by decide : 9 < 11) rfl
  obtain ⟨_,q5⟩ := extraField (j := 21) (k := .Let 18 EchoHandoff.stopped)
    point (by decide : 10 < 11) rfl
  let line := fun i => cursor w.ctrl.saved (tick+36+i) (body.inside (9+i))
  have a : Segment p g b 1 (line 0) (middle w x (flag w x bs index t))
      (line 1) (middle w x (amount w x bs index t)) :=
    flat q0 (by decide) (by omega) (h.during eff.typedFlag _ _) done.cast rfl
  have d : Segment p g b 1 (line 1) (middle w x (amount w x bs index t))
      (line 2) (middle w x (sum w x bs index t)) :=
    flat q1 (by decide) (by omega) (h.during done.typedAmount _ _) done.add rfl
  have e : Segment p g b 1 (line 2) (middle w x (sum w x bs index t))
      (line 3) (middle w x (filled w x bs index t)) :=
    flat q2 (by decide) (by omega) (h.during done.typedSum _ _) done.assign rfl
  have last : Segment p g b 1 (line 3) (middle w x (filled w x bs index t))
      (line 4) (middle w x (got w x bs index t)) :=
    flat q3 (by decide) (by omega) (h.during done.typedFill _ _) done.last rfl
  have acc : Segment p g b 1 (line 4) (middle w x (got w x bs index t))
      (line 5) (middle w x (resetAt (got w x bs index t))) :=
    flat q4 (by decide) (by omega) (h.during done.typedGot _ _) reset.acc rfl
  have stop : Segment p g b 1 (line 5) (middle w x (resetAt (got w x bs index t)))
      (line 6) (after w x (EchoHandoff.initial (got w x bs index t))) :=
    flat q5 (by decide) (by omega) (h.during reset.typedAcc _ _) reset.stop rfl
  exact a.chain (d.chain (e.chain (last.chain (acc.chain stop))))


theorem reserved (state : State p g x y t bs index n) (w : Start) :
    Reserved x y (flag w x bs index t) := by
  unfold flag copy raw
  repeat' apply Reserved.write _ (by decide)
  exact (state.reserved.write (i := 10) (by decide) _).receive _

theorem reusable (state : State p g x y t bs index n) (w : Start) :
    Reusable (flag w x bs index t) := by
  have before : Reusable t := ⟨state.round.slot,state.round.tickets⟩
  unfold flag copy raw
  repeat' apply Reusable.write _ (by decide)
  exact (before.write (i := 10) (by decide) _).receive _

theorem held (state : State p g x y t bs index n) (w : Start) :
    Reserved x y (EchoHandoff.initial (got w x bs index t)) ∧
    Reusable (EchoHandoff.initial (got w x bs index t)) := by
  unfold EchoHandoff.initial got filled sum amount
  constructor
  · iterate 6 apply Reserved.write _ (by decide)
    exact reserved state w
  iterate 6 apply Reusable.write _ (by decide)
  exact reusable state w

#print axioms accumulate
#print axioms reserved
#print axioms reusable
#print axioms held
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
