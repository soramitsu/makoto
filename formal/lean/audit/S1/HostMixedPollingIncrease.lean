import HostMixedPollingCount

/-! Execute the counter test, conditional and increment from
    the empty arm after a successful result. -/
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

def resumeAt (a : Mutex.Start) (l : Raw.Loop) (tail : Raw.Spine Raw.Window)
    (n : Nat) (s : Store) :=
  Mutex.movedTo a (cursor [] 0 (.block ⟨l.body,7⟩ :: tail) n) s

def updating (a : Mutex.Start) (l : Raw.Loop) (tail : Raw.Spine Raw.Window)
    (n : Nat) (s : Store) :=
  Mutex.movedTo a (cursor l.body 9 tail (n+3)) (bumped s)

theorem increasePath (base : Frame p f a) (live : Empty p f s fd cap) (ops : Tail f l hi lo)
    (paid : n+3 ≤ b.steps) :
    Lead p b f [0,45,46,47,0] (resumeAt a l tail n s) (updating a l tail n s) := by
  obtain ⟨_,test⟩ := ops.test
  obtain ⟨_,branchAt⟩ := ops.branch
  obtain ⟨_,assign⟩ := ops.assign
  obtain ⟨first,second,_,here,_,_⟩ := changes live ops
  have run : Listener.Positive.steps b p f [0,45,46,47,0] (resumeAt a l tail n s) =
      some (updating a l tail n s) := by
    refine (pop base live (by rfl : ([] : Raw.Block)[0]? = none) b n).trans ?_
    refine (Capacity.bind base first.toLocal test (by omega : n < b.steps)
      (EchoParent.bindStep base.caller live.toClean (by decide) (less live ops) (bitLive _))).trans ?_
    refine (branch base first branchAt here (by omega : n+1 < b.steps)).trans ?_
    have read : (increase hi)[0]? = some ⟨.Let 30 increment,47,hi⟩ := rfl
    refine (Capacity.bind base second.toLocal read (by omega : n+2 < b.steps)
      (EchoParent.bindStep base.caller first.toClean (by decide) (more first)
        (numberLive ..))).trans ?_
    exact pop base second (by rfl : (increase hi)[1]? = none) b (n+3)
  refine Listener.Configured.Discovery.ordinary run (by decide) ?_
  apply Listener.Configured.Discovery.inactive (i := 49) _ (by decide)
  simp [Raw.Full.place,updating,Mutex.movedTo,cursor,Raw.machine,Raw.advance,assign]

#print axioms increasePath
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
