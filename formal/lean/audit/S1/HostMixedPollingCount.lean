import HostMixedPollingSuffix

/-! The first successful accept advances the count from zero
    to one. Its assignment must target a writable slot. -/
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

def room (s : Store) := EchoReceive.put s 29 (bit true)

def bumped (s : Store) := EchoReceive.put (room s) 30 (number 1 .U64)

def counted (s : Store) := EchoReceive.put (bumped s) 22 (number 1 .U64)

theorem changes (live : Empty p f s fd cap) (ops : Tail f l hi lo) :
    Empty p f (room s) fd cap ∧ Empty p f (bumped s) fd cap ∧
    Local p f (counted s) fd cap ∧ (room s).locals[29]? = some (bit true) ∧
    (bumped s).locals[30]? = some (number 1 .U64) ∧
    (counted s).locals[22]? = some (number 1 .U64) := by
  have first : Empty p f (room s) fd cap := live.flag (by decide) (by decide) ops.ready _
  have second : Empty p f (bumped s) fd cap :=
    first.write (by decide) ops.result rfl (EchoReceive.numberFree ..) (by intro eq; contradiction)
  exact ⟨first,second,second.toLocal.write (by decide) (by decide) ops.count rfl (EchoReceive.numberFree ..),
    live.toClean.atSlot (by decide) _,first.toClean.atSlot (by decide) _,
    second.toClean.atSlot (by decide) _⟩

theorem less (live : Empty p f s fd cap) (ops : Tail f l hi lo) :
    Raw.Full.compute s compareLimit = .ok (bit true,s) := by
  rw [compareLimit,Raw.Full.compute,EchoReceive.copy live.count (numberLive ..) (EchoReceive.numberFree ..)]
  have read : Raw.Full.constant (.Int "18446744073709551615" .U64) =
      some (number 18446744073709551615 .U64) := by
    rw [Raw.Full.constant,ops.parsed]
    rfl
  simp only [must,Bind.bind,Except.bind,readOperand,read]
  rfl

theorem more (live : Empty p f s fd cap) :
    Raw.Full.compute s increment = .ok (number 1 .U64,s) := by
  rw [increment,Raw.Full.compute,EchoReceive.copy live.count (numberLive ..) (EchoReceive.numberFree ..)]
  have read : readOperand s (.Const (.Int "1" .U64)) = some (number 1 .U64,s) := by cbv
  simp only [must,Bind.bind,Except.bind,read]
  rfl

theorem assignment (base : Frame p f a) (live : Empty p f s fd cap) (ops : Tail f l hi lo) :
    Machine.perform p
      (EchoParent.action a.data.host.calls (bumped s) a.data.host.world a.data.host.tape)
      (.Assign ⟨22,[]⟩ (.Copy 30)) = .ok
        {data := EchoParent.action a.data.host.calls (counted s) a.data.host.world a.data.host.tape} := by
  obtain ⟨_,second,_,_,here,_⟩ := changes live ops
  simp [EchoParent.action,Machine.perform,Machine.marked,Machine.ordinary,Machine.put,
    Calls.perform,base.caller.active,base.caller.fn,must,Bind.bind,Except.bind,base.caller.views,
    Calls.inside,Calls.write,require,ops.writable,EchoReceive.copy here (numberLive ..)
    (EchoReceive.numberFree ..),second.toClean.set (by decide : 22 ≤ 30) (numberLive ..),counted,
    pure,Except.pure]

#print axioms changes
#print axioms less
#print axioms more
#print axioms assignment
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
