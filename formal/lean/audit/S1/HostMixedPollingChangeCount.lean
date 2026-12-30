import HostMixedPollingRangeCount

/-! The selected increment or retained value is copied into
    the actual mutable slot, preserving the listener metadata. -/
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

variable {v w child : Mutex.Start} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame}

namespace Count

theorem changes (live : Count p f s fd cap total) (ops : Tail f l hi lo) :
    Count p f (room s total) fd cap total ∧ Count p f (bumped s total) fd cap total ∧
    Count p f (counted s total) fd cap (EchoCounter.increment total) ∧
    (room s total).locals[29]? = some (bit (decide (total < EchoCounter.ceiling))) ∧
    (bumped s total).locals[30]? = some (number (EchoCounter.increment total) .U64) ∧
    (counted s total).locals[22]? = some (number (EchoCounter.increment total) .U64) := by
  have fit : Raw.Full.fits p true 64 (.Int .U64) (number (EchoCounter.increment total) .U64) = true := by
    simp only [number,Raw.Full.fits,decide_true,Bool.true_and,live.bound ops]
  have first : Count p f (room s total) fd cap total :=
    live.flag (by decide) (by decide) ops.ready _
  have second : Count p f (bumped s total) fd cap total :=
    first.write (by decide) ops.result fit (EchoReceive.numberFree ..)
      (fun eq => False.elim ((by decide : 30 ≠ 26) eq))
  have last := second.toLocal.write (by decide : 18 ≤ 22) (by decide) ops.count
    (val := number (EchoCounter.increment total) .U64) fit (EchoReceive.numberFree ..)
  have written : (counted s total).locals[22]? = some (number (EchoCounter.increment total) .U64) :=
    second.toClean.atSlot (by decide) _
  exact ⟨first,second,⟨last,(putOther (by decide : 22 ≠ 21)).trans second.parent,written⟩,
    live.toClean.atSlot (by decide) _,first.toClean.atSlot (by decide) _,written⟩

theorem assignment (base : Frame p f a) (live : Count p f s fd cap total) (ops : Tail f l hi lo) :
    Machine.perform p
      (EchoParent.action a.data.host.calls (bumped s total) a.data.host.world a.data.host.tape)
      (.Assign ⟨22,[]⟩ (.Copy 30)) = .ok
        {data := EchoParent.action a.data.host.calls (counted s total) a.data.host.world a.data.host.tape} := by
  obtain ⟨_,second,_,_,here,_⟩ := changes live ops
  simp [EchoParent.action,Machine.perform,Machine.marked,Machine.ordinary,Machine.put,
    Calls.perform,base.caller.active,base.caller.fn,must,Bind.bind,Except.bind,base.caller.views,
    Calls.inside,Calls.write,require,ops.writable,EchoReceive.copy here (numberLive ..)
    (EchoReceive.numberFree ..),second.toClean.set (by decide : 22 ≤ 30) (numberLive ..),counted,
    pure,Except.pure]


#print axioms changes
#print axioms assignment
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
