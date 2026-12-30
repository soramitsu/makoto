import HostMixedShutdownWorkerRoundWorld
import HostMixedShutdownWorkerDecisionSend

/-! Both network operations advance the same effect and consume
    one tape item. Keep a preimage so the frame layout applies at
    the lock even after the sender has advanced the world. -/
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


open Worker (IOState)

def Charged (io : IOState emptyObs) : Prop :=
  ∃ previous : IOState emptyObs, io.world = Host.charge .recv previous.world ∧
    io.tape = HostLive.Machine.tail previous.tape

def prior (w : Start) (io : IOState emptyObs) : Mem :=
  ⟨w.data.host.calls,io.world,io.tape⟩

def latest (w : Start) (io : IOState emptyObs) :=
  update w (prior w io)

def atLock (w : Start) (io : IOState emptyObs) (body : EchoStart.Body) (t : Store) (tick : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved tick (body.inside 16))
    ⟨HostLive.Machine.put w.data.host.calls t,io.world,io.tape⟩

theorem readCharged (w : Start) (x : Int) : Charged (Scan.Decision.io w x) :=
  ⟨⟨w.data.host.world,w.data.host.tape⟩,rfl,rfl⟩

theorem sendCharged (io : IOState emptyObs) :
    Charged ⟨Host.charge .send io.world,HostLive.Machine.tail io.tape⟩ :=
  ⟨io,rfl,rfl⟩

theorem lockedAt {io before : IOState emptyObs}
    (world : io.world = Host.charge .recv before.world)
    (tape : io.tape = HostLive.Machine.tail before.tape) :
    atLock w io body t tick = Exit.locked (latest w before) x body t tick := by
  simp only [atLock,world,tape]
  rfl

#print axioms readCharged
#print axioms sendCharged
#print axioms lockedAt
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
