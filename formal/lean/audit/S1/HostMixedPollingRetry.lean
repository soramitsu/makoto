import HostMixedPollingSign

/-! A refused accept returns to the listener's own loop
    header. The continue is the terminal step of discovery,
    and it produces no second host request. -/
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

open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

theorem retry (base : Frame p f a) (live : Empty p f s fd cap) (mark : Spans)
    (loop : Raw.Retry.listener body = some l) (paid : n < b.steps) :
    let q := Mutex.movedTo a
      (cursor (retryCode mark) 0 (.block ⟨l.body,7⟩ :: spine body l) n) s
    let w := Mutex.movedTo a (loopAt body l false (n+1)) s
    Path p b f [44] q w ∧ seen b p f [44] q = [] ∧ Listener.header w = true := by
  intro q w
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  have entered : Listener.header w = true := by
    simp [w,loopAt,state,Mutex.movedTo,Listener.header,site]
  have fetch : (retryCode mark)[0]? = some ⟨.Continue 0,44,mark.retry⟩ := rfl
  have taken : Listener.Positive.steps b p f [44] q = some w := by
    refine Capacity.ordinary (xs := []) (mark := .cont) (ad := {})
      (s := s) (c' := loopAt body l false (n+1))
      base live.toLocal fetch paid rfl rfl rfl (EchoParent.skip base.caller true) ?_
    simp only [Raw.step,cursor,Raw.dispatch,Raw.machine,Raw.advance,fetch,
      Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,
      show ¬n+1 > b.steps by omega]
    rfl
  obtain ⟨_,quiet,v,step,last⟩ := silentStep taken
  change some v = some w at last
  cases Option.some.inj last
  exact ⟨.last step (by simp [stop,entered]),
    ((head step).2.2 []).trans (by rw [quiet];rfl),entered⟩

#print axioms retry
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
