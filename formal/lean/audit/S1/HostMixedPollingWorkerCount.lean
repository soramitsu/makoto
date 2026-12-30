import HostMixedPollingIssueCount

/-! The auxiliary record is not a worker capture. Both legal
    frames produce the same socket, wake tag and two copied roots. -/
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

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

namespace WaitingFork

def job (v : Mutex.Start) (status : Int) (cap : Nat) :=
  EchoSpawn.request (Mutex.attach v status (waiter cap)) (installedCells.args status (waiter cap))

theorem prepare (h : WaitingFork p f body l fd cap total v status)
    (shared : EchoShared.check p = true) :
    EchoSpawn.prepare p (Mutex.attach v status (waiter cap)) 3 =
      some (installedCells.args status (waiter cap)) := by
  have ready := (EchoParent.parentReady shared installedCells h.signed (waiterRange cap)).1
  obtain ⟨_,_,tag,_,fits,_⟩ := EchoSpawn.checked.mp ready
  apply EchoSpawn.checked.mpr
  refine ⟨shared,?_,tag,installedCells.legal,fits,?_⟩
  · unfold Mutex.attach
    rcases h.held with held | held <;> rw [held] <;>
      exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  apply HostSpawn.accepted.mpr
  refine ⟨?_,List.Subset.refl _⟩
  unfold Mutex.attach
  rcases h.held with held | held <;> rw [held] <;> rfl

theorem startWorker (h : WaitingFork p f body l fd cap total v status)
    (verified : EchoStart.verify p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (parent : Mutex.Start) :
    ∃ child w, Relay.run p (job v status cap) 4 7
      (Relay.echo installedCells status (waiter cap)) worker parent = some (child,w) := by
  obtain ⟨g,entry,span,point⟩ := EchoStart.verified verified
  have valid := Relay.echoReady point h.signed (waiterRange cap) space installedCells
  obtain ⟨_,_,args,x,y,body,_,dest,_,_,_,start,ran,_⟩ :=
    EchoClosure.start (m := installedCells.mu) (a := installedCells.atom) point.closure
      rfl rfl status (waiter cap) worker space.1 space.2
  have beginAt : Raw.beginAt Raw.machine p (job v status cap).tag =
      some ⟨EchoClosure.caller args x y 0,[],0⟩ := start
  unfold Relay.run
  change Relay.admissible p (job v status cap) 4 7
    (Relay.echo installedCells status (waiter cap)) worker = true at valid
  simp only [valid,dest,beginAt,ran,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
  exact ⟨_,_,rfl⟩


#print axioms prepare
#print axioms startWorker
end WaitingFork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
