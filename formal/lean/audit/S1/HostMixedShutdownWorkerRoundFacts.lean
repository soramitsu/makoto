import HostMixedShutdownWorkerRoundEnter
import HostMixedShutdownDrainHeld
import HostMixedShutdownWorkerRoundCharged

/-! The first drain iteration carries the exact received count,
    outer round, socket and reusable fields of the retained prefix. -/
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


open Raw.EchoBudget Raw.EchoBudget.Guards
open Scan (scanLoop waiting)
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Workers (roundWatch)
variable {s : Store} {len : Nat}

theorem facts (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (check : Scan.types p = true)
    (read : EchoHandoff.Opened t s x bs index n (response w x bs index))
    (typedAt : typed p g s = true)
    (reserved : Reserved x y s) (reusable : Reusable s)
    (depth : 0 < w.data.host.calls.room)
    (paid : Raw.EchoBudget.Guards.Ready p b (roundWatch n) (sampleAt w x body s tick)) :
    let len := width w x bs index
    let c := cursor w.ctrl.saved (tick+3) (waiting body inner 0)
    0 < len ∧
    Send.Drain.Held x y (response w x bs index).status.toNat n s ∧
    alignedService p g b c (Send.data w.data.host.calls (EchoFrameCall.headState s len)
      (Scan.Decision.io w x)) = true ∧
    Send.Credit p b c (Send.Drain.watch n len) ∧
    Before p g b 5 (sampleAt w x body s tick) (atDrain w x body inner s len tick) := by
  have bound := read.start.ready.fits
  obtain ⟨room,innerPaid⟩ := innerReady point bound paid
  obtain ⟨typedHead,path⟩ := enter h point check read typedAt depth room
  have positive := read.fresh
  refine ⟨by unfold width;omega,
    ⟨reserved,reusable,read.rounds,read.bound,h.range,read.got,?_⟩,
    h.during typedHead _ _,innerPaid,path⟩
  apply (Raw.Full.rangeEq ..).mpr
  change 0 ≤ ((response w x bs index).status.toNat : Int) ∧
    ((response w x bs index).status.toNat : Int) < 2^64
  omega

#print axioms facts
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
