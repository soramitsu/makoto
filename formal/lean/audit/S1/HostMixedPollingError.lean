import HostMixedPollingPath

/-! A negative status forces the real configured scheduler
    to return to the loop header. It consumes ten ticks when
    the limit is zero and eleven for each positive limit. -/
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

open Listener.Configured.Discovery (Path witness)
open Relay.Entry.Suffix (seen)

def repeatAt (a : Mutex.Start) (body : Raw.Block) (l : Raw.Loop)
    (n : Nat) (s : Store) (fd : Int) (cap : Nat) :=
  enterAt (charged a) body l false (n+due cap+5) (signed (checked s cap) (answer a fd))

theorem errorResult (base : Frame p f a) (live : Empty p f s fd cap)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (failure : answer a fd < 0) (paid : n+due cap+5 ≤ b.steps) (fresh : Bool) :
    let q := enterAt a body l fresh n s
    let v := repeatAt a body l n s fd cap
    Listener.Configured.receive p b q = some (true,v,answer a fd) ∧
      Listener.Configured.discover p b f 41 q = some (routeTo cap [44]) ∧
      Frame p f (charged a) ∧ Empty p f (store v) fd cap := by
  intro q v
  obtain ⟨_,valid,_,_,slot,_⟩ := slots (next live src).2.2.1 src a
  have chosen : readyAt a body l mark n s fd cap =
      Mutex.movedTo (charged a)
        (cursor (retryCode mark) 0 (.block ⟨l.body,7⟩ :: spine body l) (n+due cap+4))
        (signed (checked s cap) (answer a fd)) := by
    simp only [readyAt,choice,arm,if_pos failure]
  have go : Path p b f [44] (readyAt a body l mark n s fd cap) v ∧
      seen b p f [44] (readyAt a body l mark n s fd cap) = [] ∧ Listener.header v = true := by
    rw [chosen]
    exact retry (retained base) valid mark loop paid
  obtain ⟨path,log⟩ := traced base live loop src (by omega : n+due cap+4 ≤ b.steps)
    fresh go.1 go.2.1
  have size : (routeTo cap [44]).length ≤ 41 := by
    unfold routeTo waiting route
    split <;> decide
  have status : (store v).locals[27]? = some (number (answer a fd) .I64) := slot
  have result : Listener.result true v = some (answer a fd) := by
    simp [Listener.result,status,number,failure,go.2.2,guard]
  have events : v.data.host.world.history.length = q.data.host.world.history.length+1 := by
    change (a.data.host.world.history ++ [_]).length = a.data.host.world.history.length+1
    simp
  refine ⟨witness.mpr ?_,path.found size,retained base,valid⟩
  refine ⟨eligibleAt base live loop,⟨f,_,base.caller.fn,Nat.le_trans size (by decide),path,
    _,_,log,rfl,rfl⟩,result,go.2.2,events,?_,paid⟩
  change n < n+due cap+5
  omega

#print axioms errorResult
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
