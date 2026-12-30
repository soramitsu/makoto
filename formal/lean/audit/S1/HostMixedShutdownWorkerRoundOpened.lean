import HostMixedShutdownWorkerRoundAdvance

/-! The same deterministic host operations establish EchoHandoff.Opened
    and the typed scanner state, with the retained prefix in the buffer. -/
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


theorem ReadEffects.trace (h : ReadEffects p g sp w x bs index t) (done : Counted p g w x bs index t)
    (reset : Reset p g w x (got w x bs index t)) (yes : 0 < (response w x bs index).status) :
    EchoReceive.Trace p (EchoHandoff.path sp)
      (host w t) (after w x (EchoHandoff.initial (got w x bs index t))) := by
  have guard := h.guard
  rw [decide_eq_false (Int.not_le.mpr yes)] at guard
  exact .step h.first <| .step h.ask <| .step h.keep <| .step h.compare <| .step guard <|
    .step done.cast <| .step done.add <| .step done.assign <| .step done.last <|
    .step reset.acc <| .step reset.stop (.done _)


theorem activated (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (state : State p g x y t bs index n)
    (eff : ReadEffects p g sp w x bs index t)
    (done : Counted p g w x bs index t) (reset : Reset p g w x (got w x bs index t))
    (yes : 0 < (response w x bs index).status) :
    EchoHandoff.Opened t (EchoHandoff.initial (got w x bs index t)) x bs index n
      (response w x bs index) := by
  have wide := state.reserved.capacity
  obtain ⟨a,trace,read⟩ := point.receive h.who.active h.who.views state.round (by omega)
    w.data.host.world w.data.host.tape yes
  have one := WorkerTurn.runs trace
  have two := WorkerTurn.runs (eff.trace done reset yes)
  have eq : a = EchoHandoff.initial (got w x bs index t) :=
    congrArg (fun m : Mem => m.calls.live.store) (Option.some.inj (one.symm.trans two))
  rw [← eq]
  exact read

#print axioms ReadEffects.trace
#print axioms activated
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
