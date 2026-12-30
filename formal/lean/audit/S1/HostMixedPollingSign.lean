import HostMixedPollingHost

/-! Follow the actual returned descriptor through the sign
    comparison. Negative and successful reads take different
    arms, with the original status kept in slot 27. -/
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

def copied (s : Store) (x : Int) := EchoReceive.put (returned s x) 27 (number x .I64)

def signed (s : Store) (x : Int) :=
  EchoReceive.put (copied s x) 28 (bit (decide (x < 0)))

def choice (l : Raw.Loop) (mark : Spans) (tail : Raw.Spine Raw.Window) (n : Nat) (x : Int) :=
  arm l.body 6 tail (n+2) (if x < 0 then retryCode mark else [])

theorem slots (live : Empty p f s fd cap) (src : Script p f l mark) (a : Mutex.Start) :
    let x := answer a fd
    Empty p f (copied s x) fd cap ∧ Empty p f (signed s x) fd cap ∧
      (returned s x).locals[26]? = some (number x .I64) ∧
      (copied s x).locals[27]? = some (number x .I64) ∧
      (signed s x).locals[27]? = some (number x .I64) ∧
      (signed s x).locals[28]? = some (bit (decide (x < 0))) := by
  intro x
  have ret := returnedOK live src a
  have cp : Empty p f (copied s x) fd cap :=
    ret.status (by decide) src.socket x (EchoParent.signed _ _)
  have right : (copied s x).locals[27]? = some (number x .I64) := ret.toClean.atSlot (by decide) _
  exact ⟨cp,cp.flag (by decide) (by decide) src.retry _,live.toClean.atSlot (by decide) _,
    right,(putOther (by decide : 28 ≠ 27)).trans right,cp.toClean.atSlot (by decide) _⟩

theorem sign (base : Frame p f a) (live : Empty p f s fd cap)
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
  have now := retained base
  refine (Capacity.bind now cp.toLocal copy (by omega : n < b.steps)
    (EchoParent.useStep now.caller (returnedOK live src a).toClean (by decide)
      read (EchoReceive.numberLive ..))).trans ?_
  refine (Capacity.bind now valid.toLocal test (by omega : n+1 < b.steps)
    (EchoParent.bindStep now.caller cp.toClean (by decide)
      (EchoParent.negativeTest slot) (bitLive _))).trans ?_
  refine (branch (tail := tail) (xs := xs) now valid chooseAt flag paid).trans ?_
  simp [choice,x]

theorem toArm (base : Frame p f a) (live : Empty p f s fd cap)
    (src : Script p f l mark) (paid : n+3 ≤ b.steps) :
    let x := answer a fd
    Lead p b f [41,42,43] (Mutex.movedTo (charged a) (cursor l.body 4 tail n) (returned s x))
      (Mutex.movedTo (charged a) (choice l mark tail n x) (signed s x)) := by
  intro x
  have taken := sign (tail := tail) (xs := []) base live src paid
  refine Listener.Configured.Discovery.ordinary taken (by decide) ?_
  unfold choice
  split <;> rfl

#print axioms slots
#print axioms sign
#print axioms toArm
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
