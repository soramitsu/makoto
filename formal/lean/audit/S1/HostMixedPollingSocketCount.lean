import HostMixedPollingHandoffCount
import HostMixedPollingReadCount

/-! Counted service reaches the first clone with exactly one
    accepted host reply and an updated or saturated live count. -/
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
def socketAt (a : Mutex.Start) (body : Raw.Block) (l : Raw.Loop)
    (n : Nat) (s : Store) (fd : Int) (cap total : Nat) :=
  sharing (charged a) l (spine body l) (n+due cap+4) (signed (checked s cap) (answer a fd)) total

theorem socketSlot {status : Int} (slot : s.locals[27]? = some (number status .I64)) :
    (counted s total).locals[27]? = some (number status .I64) := by
  unfold counted bumped room
  rw [putOther (by decide : 22 ≠ 27),putOther (by decide : 30 ≠ 27),
    putOther (by decide : 29 ≠ 27),slot]

theorem socketResult (base : Frame p f a) (live : Count p f s fd cap total)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (openCap : cap = 0 ∨ total < cap) (good : 0 ≤ answer a fd) (paid : n+due cap+8 ≤ b.steps) (fresh : Bool) :
    let q := enterAt a body l fresh n s
    let v := socketAt a body l n s fd cap total
    Listener.Configured.receive p b q = some (false,v,answer a fd) ∧
      Listener.Configured.discover p b f 41 q = some (routeTo cap (counterPath total)) ∧
      0 < answer a fd := by
  intro q v
  obtain ⟨_,valid,_,_,slot,_⟩ := slots (next live src).2.2.1 src a
  have chosen : readyAt a body l mark n s fd cap =
      resumeAt (charged a) l (spine body l) (n+due cap+4)
        (signed (checked s cap) (answer a fd)) := by
    simp only [readyAt,choice,arm,resumeAt,if_neg (Int.not_lt.mpr good)]
  have go : Path p b f (counterPath total) (readyAt a body l mark n s fd cap) v ∧
      seen b p f (counterPath total) (readyAt a body l mark n s fd cap) = [] ∧ sharedCopy v = true := by
    rw [chosen]
    exact handoff (Polling.retained base) valid ops paid
  obtain ⟨path,log⟩ := traced base live loop src openCap (by omega : n+due cap+4 ≤ b.steps)
    fresh go.1 go.2.1
  have size : (routeTo cap (counterPath total)).length ≤ 41 := by
    unfold routeTo waiting route counterPath bumpSites
    split <;> split <;> decide
  have status : (store v).locals[27]? = some (number (answer a fd) .I64) := socketSlot slot
  have pos : 0 < answer a fd := EchoParent.acceptedPositive a.data.host.tape fd good
  have result : Listener.result false v = some (answer a fd) := by
    simp [Listener.result,status,number,pos,go.2.2,guard]
  have events : v.data.host.world.history.length = q.data.host.world.history.length+1 := by
    change (a.data.host.world.history ++ [_]).length = a.data.host.world.history.length+1
    simp
  refine ⟨Listener.Configured.Discovery.witness.mpr ?_,path.found size,pos⟩
  refine ⟨eligibleAt base live loop,⟨f,_,base.caller.fn,Nat.le_trans size (by decide),path,
    _,_,log,rfl,rfl⟩,result,rfl,events,?_,paid⟩
  change n < n+due cap+8
  omega


#print axioms socketSlot
#print axioms socketResult
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
