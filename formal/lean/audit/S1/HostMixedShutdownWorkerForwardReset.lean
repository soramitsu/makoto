import HostMixedShutdownWorkerForwardCount

/-! Reset the frame scanner on this exact buffer and record the
    effects as one handoff trace for the independent entry machine. -/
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


open EchoReceive (put)
open EchoHandoff (stopped)

def resetAt (t : Store) := put t 17 (number 0 .U64)

structure Reset (p : Schema.Program) (g : Func) (w : Start) (x : Int) (t : Store) : Prop where
  acc : Machine.perform p (middle w x t) (.Let 17 (EchoStart.zero .U64)) =
    .ok {data := middle w x (resetAt t)}
  stop : Machine.perform p (middle w x (resetAt t)) (.Let 18 stopped) =
    .ok {data := middle w x (EchoHandoff.initial t)}
  typedAcc : typed p g (resetAt t) = true
  typedStop : typed p g (EchoHandoff.initial t) = true

theorem Layout.reset (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (ok : EchoFrameCall.Clear t) (typedAt : typed p g t = true) :
    Reset p g w x t := by
  have prev : compute t (EchoStart.zero .U64) = .ok (number 0 .U64,t) := by
    have c : readOperand t (.Const (.Int "0" .U64)) = some (number 0 .U64,t) := by cbv
    rw [EchoStart.zero,compute,c]
    rfl
  let a := put t 17 (number 0 .U64)
  have flag : compute a stopped = .ok (bit false,a) := by
    have c : readOperand a (.Const (.Bool false)) = some (bit false,a) := by cbv
    rw [stopped,compute,c]
    rfl
  have last : EchoFrameCall.Clear a := ok.put 17 (EchoReceive.numberFree ..)
  have acc : typed p g (resetAt t) = true :=
    localWrite typedAt point.acc (Static.hasFits (by rfl) (.number (by decide)))
  exact ⟨EchoFrameCall.Clear.localStep ok h.who (by decide : 17 ≤ 32) prev
      (EchoReceive.numberLive ..),
    EchoFrameCall.Clear.localStep last h.who (by decide : 18 ≤ 32) flag (EchoReceive.bitLive ..),
    acc,localWrite acc point.stop (Static.hasFits (by rfl) .bit)⟩

theorem Passing.trace (h : Passing p g sp w x y) (done : Counted p g w x y)
    (reset : Reset p g w x (got w x y)) :
    EchoReceive.Trace p (EchoHandoff.path sp)
      (host w (testedInput x y)) (after w x (EchoHandoff.initial (got w x y))) :=
  .step h.first <| .step h.ask <| .step h.keep <| .step h.compare <| .step h.guard <|
    .step done.cast <| .step done.add <| .step done.assign <| .step done.last <|
    .step reset.acc <| .step reset.stop (.done _)

#print axioms Layout.reset
#print axioms Passing.trace
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
