import HostMixedPollingEventCount

/-! The sign of the current reply decides whether the caller
    retries. Slot 22 remains unchanged on both paths. -/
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

namespace Count
theorem slots (live : Count p f s fd cap total) (src : Script p f l mark) (a : Mutex.Start) :
    let x := answer a fd
    Count p f (copied s x) fd cap total ∧ Count p f (signed s x) fd cap total ∧
      (returned s x).locals[26]? = some (number x .I64) ∧
      (copied s x).locals[27]? = some (number x .I64) ∧
      (signed s x).locals[27]? = some (number x .I64) ∧
      (signed s x).locals[28]? = some (bit (decide (x < 0))) := by
  intro x
  have ret := returnedOK live src a
  have cp : Count p f (copied s x) fd cap total :=
    ret.status (by decide) src.socket x (EchoParent.signed _ _)
  have right : (copied s x).locals[27]? = some (number x .I64) := ret.toClean.atSlot (by decide) _
  exact ⟨cp,cp.flag (by decide) (by decide) src.retry _,live.toClean.atSlot (by decide) _,
    right,(putOther (by decide : 28 ≠ 27)).trans right,cp.toClean.atSlot (by decide) _⟩

theorem sign (base : Frame p f a) (live : Count p f s fd cap total)
    (src : Script p f l mark) (paid : n+3 ≤ b.steps) :
    let x := answer a fd
    Listener.Positive.steps b p f (41::42::43::xs)
        (Mutex.movedTo (charged a) (cursor l.body 4 tail n) (returned s x)) =
      Listener.Positive.steps b p f xs
        (Mutex.movedTo (charged a) (choice l mark tail n x) (signed s x)) := by
  intro x
  obtain ⟨cp,valid,read,slot,_,flag⟩ := slots live src a
  obtain ⟨_,copy⟩ := src.copy
  obtain ⟨_,test⟩ := src.sign
  obtain ⟨_,chooseAt⟩ := src.branch
  have now := Polling.retained base
  refine (Capacity.bind now cp.toLocal copy (by omega : n < b.steps)
    (EchoParent.useStep now.caller (returnedOK live src a).toClean (by decide)
      read (EchoReceive.numberLive ..))).trans ?_
  refine (Capacity.bind now valid.toLocal test (by omega : n+1 < b.steps)
    (EchoParent.bindStep now.caller cp.toClean (by decide)
      (EchoParent.negativeTest slot) (bitLive _))).trans ?_
  refine (branch (tail := tail) (xs := xs) now valid chooseAt flag paid).trans ?_
  simp [choice,x]

theorem toArm (base : Frame p f a) (live : Count p f s fd cap total)
    (src : Script p f l mark) (paid : n+3 ≤ b.steps) :
    let x := answer a fd
    Lead p b f [41,42,43] (Mutex.movedTo (charged a) (cursor l.body 4 tail n) (returned s x))
      (Mutex.movedTo (charged a) (choice l mark tail n x) (signed s x)) := by
  intro x
  have taken := sign (tail := tail) (xs := []) base live src paid
  refine Listener.Configured.Discovery.ordinary taken (by decide) ?_
  unfold choice
  split <;> rfl

theorem retry (base : Frame p f a) (live : Count p f s fd cap total) (mark : Spans)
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


#print axioms slots
#print axioms sign
#print axioms toArm
#print axioms retry
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
