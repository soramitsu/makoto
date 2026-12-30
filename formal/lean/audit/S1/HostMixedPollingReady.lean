import HostMixedPollingGuard

/-! Both forms of the loop header reach the actual accept
    statement. The branch that would close the listener is
    impossible before an accepted socket. -/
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

def waiting (cap : Nat) := [32,0,32] ++ (route cap ++ [38,0])

def due (cap : Nat) := if cap = 0 then 5 else 6

theorem beforeRead (base : Frame p f a) (live : Empty p f s fd cap) (src : Script p f l mark)
    (paid : n+shift cap+1 ≤ b.steps) :
    Listener.Positive.steps b p f (route cap ++ [38,0])
      (Mutex.movedTo a (cursor l.body 0 tail n) s) =
      some (Mutex.movedTo a (cursor l.body 3 tail (n+shift cap+1)) (checked s cap)) := by
  obtain ⟨_,_,valid,flag⟩ := next live src
  obtain ⟨_,test⟩ := src.skip
  rw [guardPath base live src (by omega : n+shift cap ≤ b.steps)]
  rw [branch base valid test flag paid]
  exact pop (xs := []) base valid (by rfl : ([] : Raw.Block)[0]? = none) b (n+shift cap+1)

theorem toHost (base : Frame p f a) (live : Empty p f s fd cap)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (paid : n+due cap ≤ b.steps) (fresh : Bool) :
    Lead p b f (waiting cap) (Mutex.movedTo a (loopAt body l fresh n) s)
      (Mutex.movedTo a (cursor l.body 3 (spine body l) (n+due cap)) (checked s cap)) := by
  have ticks : n+due cap = n+1+shift cap+1 := by
    unfold due shift
    split <;> omega
  rw [ticks] at paid ⊢
  have first := start base live.toLocal loop src (by omega : n < b.steps) fresh
  refine first.append (Listener.Configured.Discovery.ordinary (beforeRead base live src paid) ?_ ?_)
  · unfold route
    split <;> decide
  obtain ⟨loc,seen⟩ := src.call
  exact Listener.Configured.Discovery.inactive (i := 40) (by
    simp [Raw.Full.place,Mutex.movedTo,cursor,Raw.machine,Raw.advance,seen]) (by decide)

theorem arrived (h : Context p req r x q addr cap) (ok : ready p = true)
    (checkedBody : check p = true) (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    ∃ l, Raw.Retry.listener (code r x q) = some l ∧
      let u := headerAt a (code r x q) l a.ctrl.ticks cap
      let v := Mutex.movedTo a
        (cursor l.body 3 (spine (code r x q) l) (u.ctrl.ticks+due cap))
        (checked (store u) cap)
      u.ctrl.ticks+due cap ≤ b.steps →
        Lead p b r.parent (waiting cap) u v ∧ Raw.Full.place Raw.machine v.ctrl.live.stack = 40 ∧
          Empty p r.parent (store v) (descriptor x addr) cap := by
  intro a
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨base,valid,_⟩ := Capacity.start h source listener filled mk
  obtain ⟨mark,src⟩ := script source loop checkedBody
  refine ⟨l,loop,?_⟩
  intro u v paid
  have live : Empty p r.parent (store u) (descriptor x addr) cap := Empty.initial valid source
  refine ⟨toHost base live loop src paid true,?_,(next live src).2.2.1⟩
  obtain ⟨loc,seen⟩ := src.call
  simp [v,Raw.Full.place,Mutex.movedTo,cursor,Raw.machine,Raw.advance,seen]

#print axioms beforeRead
#print axioms toHost
#print axioms arrived
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
