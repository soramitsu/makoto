import HostMixedPollingIncrease

/-! Assign the new count in the active frame and stop at
    the shared copy. None of the counter steps consumes a reply. -/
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

def sharing (a : Mutex.Start) (l : Raw.Loop) (tail : Raw.Spine Raw.Window)
    (n : Nat) (s : Store) :=
  Mutex.movedTo a (cursor l.body 10 tail (n+4)) (counted s)

theorem update (base : Frame p f a) (live : Empty p f s fd cap) (ops : Tail f l hi lo)
    (paid : n+4 ≤ b.steps) :
    Listener.Positive.steps b p f [49] (updating a l tail n s) =
      some (sharing a l tail n s) := by
  obtain ⟨loc,read⟩ := ops.assign
  have valid := (changes live ops).2.2.1
  refine Capacity.ordinary (xs := []) (tail := tail) (c' := cursor l.body 10 tail (n+4))
    (mark := .next) (ad := {}) base valid read (by omega : n+3 < b.steps)
    rfl rfl rfl (assignment base live ops) ?_
  have fetch : Raw.machine.fetch ⟨l.body,9⟩ =
      some (⟨.Assign ⟨22,[]⟩ (.Copy 30),49,loc⟩,⟨l.body,10⟩) := by
    simp [Raw.machine,Raw.advance,read]
  simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+3+1 > b.steps by omega]
  rfl

def counterPath : List Nat := [0,45,46,47,0] ++ [49]

theorem handoff (base : Frame p f a) (live : Empty p f s fd cap) (ops : Tail f l hi lo)
    (paid : n+4 ≤ b.steps) :
    let q := resumeAt a l tail n s
    let v := sharing a l tail n s
    Path p b f counterPath q v ∧ seen b p f counterPath q = [] ∧ sharedCopy v = true := by
  intro q v
  have lead := increasePath (tail := tail) base live ops (by omega : n+3 ≤ b.steps)
  obtain ⟨_,quiet,w,step,finish⟩ := silentStep (update (tail := tail) base live ops paid)
  cases finish
  have shared : sharedCopy v = true := by
    obtain ⟨_,site⟩ := ops.shared
    simp only [sharedCopy,v,sharing,Mutex.movedTo,cursor,Raw.machine,Raw.advance,site]
    rfl
  have done : stop v = true := by simp [stop,shared]
  refine ⟨lead.extend (.last step done),?_,shared⟩
  unfold q counterPath
  rw [lead.quiet,(head step).2.2,quiet]
  rfl

#print axioms update
#print axioms handoff
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
