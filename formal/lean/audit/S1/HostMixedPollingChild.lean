import HostMixedPollingWindow
import HostCellRelayEcho

/-! Create the worker from the concrete socket and parent tag.
    The closure needs one step and a second stack frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

abbrev installedCells := Worker.Joint.Single.cells

theorem waiterRange (cap : Nat) : Raw.Data.inRange .U64 (waiter cap) = true := by
  unfold waiter
  split <;> rfl

theorem Snapshot.prepare (h : Snapshot p f body l fd cap v status)
    (shared : EchoShared.check p = true) :
    EchoSpawn.prepare p (installedCells.parent status (waiter cap)) 3 =
      some (installedCells.args status (waiter cap)) :=
  (EchoParent.parentReady shared installedCells h.signed (waiterRange cap)).1

theorem Snapshot.startWorker (h : Snapshot p f body l fd cap v status)
    (verified : EchoStart.verify p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (parent : Mutex.Start) :
    ∃ child w, Relay.run p (Relay.request installedCells status (waiter cap)) 4 7
      (Relay.echo installedCells status (waiter cap)) worker parent = some (child,w) := by
  obtain ⟨g,entry,span,point⟩ := EchoStart.verified verified
  have valid := Relay.echoReady point h.signed (waiterRange cap) space installedCells
  obtain ⟨_,_,args,x,y,body,_,dest,_,_,_,start,ran,_⟩ :=
    EchoClosure.start (m := installedCells.mu) (a := installedCells.atom) point.closure
      rfl rfl status (waiter cap) worker space.1 space.2
  have beginAt : Raw.beginAt Raw.machine p (Relay.request installedCells status (waiter cap)).tag =
      some ⟨EchoClosure.caller args x y 0,[],0⟩ := start
  unfold Relay.run
  change Relay.admissible p (Relay.request installedCells status (waiter cap)) 4 7
    (Relay.echo installedCells status (waiter cap)) worker = true at valid
  simp only [valid,dest,beginAt,ran,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
  exact ⟨_,_,rfl⟩

#print axioms waiterRange
#print axioms Snapshot.prepare
#print axioms Snapshot.startWorker
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
