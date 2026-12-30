import HostMixedPollingGuardCount
import HostMixedPollingReplyCount

/-! The bounded discovery path includes one host answer. A
    negative answer preserves the exact count at the next header. -/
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

open Listener.Configured.Discovery (witness)

theorem traced {v : Mutex.Start} (base : Frame p f a) (live : Count p f s fd cap total)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (openCap : cap = 0 ∨ total < cap) (paid : n+due cap+4 ≤ b.steps) (fresh : Bool)
    (tail : Path p b f xs (readyAt a body l mark n s fd cap) v)
    (silent : seen b p f xs (readyAt a body l mark n s fd cap) = []) :
    let q := enterAt a body l fresh n s
    Path p b f (routeTo cap xs) q v ∧ seen b p f (routeTo cap xs) q =
      [(EchoParent.acceptSite fd,(a.data.host.tape 0 (EchoParent.acceptSite fd)).val)] := by
  intro q
  let k := spine body l
  let t := checked s cap
  let w := Mutex.movedTo (charged a) (cursor l.body 4 k (n+due cap+1)) (returned t (answer a fd))
  have valid := (next live src).2.2.1
  have first := toHost base live loop src openCap (by omega : n+due cap ≤ b.steps) fresh
  have step := host (tail := k) base valid src (by omega : n+due cap < b.steps)
  have lead := toArm (tail := k) base valid src (by omega : n+due cap+1+3 ≤ b.steps)
  have next : stop w = false := by
    obtain ⟨loc,site⟩ := src.copy
    exact Listener.Configured.Discovery.inactive (i := 41) (by
      simp [w,Raw.Full.place,Mutex.movedTo,cursor,Raw.machine,Raw.advance,site]) (by decide)
  refine ⟨first.extend (.more step next (lead.extend tail)),?_⟩
  unfold routeTo q enterAt
  rw [first.quiet,(head step).2.2,event base valid src,lead.quiet]
  exact congrArg (fun ys => [(EchoParent.acceptSite fd,
    (a.data.host.tape 0 (EchoParent.acceptSite fd)).val)] ++ ys) silent

theorem eligibleAt (base : Frame p f a) (live : Count p f s fd cap total)
    (loop : Raw.Retry.listener body = some l) :
    eligible (enterAt a body l first n s) = true := by
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  have vacant := (base.valid live.toLocal (loopAt body l first n)).2
  have who : (enterAt a body l first n s).data.host.calls.live.fid = 10 := base.caller.active
  have clear : Constructor.current (enterAt a body l first n s) = none := rfl
  have top : Listener.Configured.loopTop (enterAt a body l first n s) = true := by
    simp [Listener.Configured.loopTop,enterAt,Mutex.movedTo,loopAt,state,site]
  have active : (enterAt a body l first n s).ctrl.live.fid = 10 := rfl
  change Mutex.Accept.vacant (enterAt a body l first n s).data = true at vacant
  simp [eligible,active,who,vacant,clear,top]

theorem errorResult (base : Frame p f a) (live : Count p f s fd cap total)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (failure : answer a fd < 0) (openCap : cap = 0 ∨ total < cap) (paid : n+due cap+5 ≤ b.steps) (fresh : Bool) :
    let q := enterAt a body l fresh n s
    let v := repeatAt a body l n s fd cap
    Listener.Configured.receive p b q = some (true,v,answer a fd) ∧
      Listener.Configured.discover p b f 41 q = some (routeTo cap [44]) ∧
      Frame p f (charged a) ∧ Count p f (store v) fd cap total := by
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
    exact retry (Polling.retained base) valid mark loop paid
  obtain ⟨path,log⟩ := traced base live loop src openCap (by omega : n+due cap+4 ≤ b.steps)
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
  refine ⟨witness.mpr ?_,path.found size,Polling.retained base,valid⟩
  refine ⟨eligibleAt base live loop,⟨f,_,base.caller.fn,Nat.le_trans size (by decide),path,
    _,_,log,rfl,rfl⟩,result,go.2.2,events,?_,paid⟩
  change n < n+due cap+5
  omega


#print axioms traced
#print axioms eligibleAt
#print axioms errorResult
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
