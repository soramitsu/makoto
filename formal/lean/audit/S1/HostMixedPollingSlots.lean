import HostMixedPollingSource

/-! Retain the no-accepts-yet invariant as the loop writes
    its transient slots. A second iteration may overwrite
    the prior result, including a negative socket number. -/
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

structure Empty (p : Schema.Program) (f : Func) (s : Store) (fd : Int) (cap : Nat) :
    Prop extends Local p f s fd cap where
  parent : s.locals[21]? = some (number (waiter cap) .U64)
  count : s.locals[22]? = some (number 0 .U64)

theorem Empty.initial (live : Local p f s fd cap) (source : Layout p f body z) :
    Empty p f (seeded s cap) fd cap := by
  have poll := (seededOK live source).1
  exact ⟨(typedSeed live source).2,poll.parent,poll.count⟩

theorem Empty.write {ty : Schema.Ty} {val : Raw.Full.Value}
    (live : Empty p f s fd cap) (lo : 23 ≤ i) (decl : field f i ty = true)
    (fits : Raw.Full.fits p true 64 ty val = true) (free : val.owners = [])
    (slot : i = 26 → ∃ x, val = number x .I64) :
    Empty p f (EchoReceive.put s i val) fd cap := by
  refine ⟨⟨⟨live.toClean.write _ free,live.positive,live.signed,
    (putOther (by omega : i ≠ 3)).trans live.limit,
    (putOther (by omega : i ≠ 5)).trans live.listener,?_⟩,
    assigned live.shape decl fits,(putOther (by omega : i ≠ 12)).trans live.mutex,
    (putOther (by omega : i ≠ 17)).trans live.counter⟩,
    (putOther (by omega : i ≠ 21)).trans live.parent,
    (putOther (by omega : i ≠ 22)).trans live.count⟩
  unfold HostLive.available
  by_cases eq : i = 26
  · obtain ⟨x,rfl⟩ := slot eq
    subst i
    rw [live.toClean.atSlot (by decide : 26 ≤ 30)]
    rfl
  rw [putOther eq]
  exact live.avail

theorem Empty.flag (live : Empty p f s fd cap) (lo : 23 ≤ i) (ne : i ≠ 26)
    (decl : field f i .Bool = true) (bitValue : Bool) :
    Empty p f (EchoReceive.put s i (bit bitValue)) fd cap :=
  live.write lo decl (by cases bitValue <;> rfl) (bitFree _) (fun eq => False.elim (ne eq))

theorem Empty.status (live : Empty p f s fd cap) (lo : 23 ≤ i)
    (decl : field f i (.Int .I64) = true) (x : Int) (fits : Raw.Data.inRange .I64 x = true) :
    Empty p f (EchoReceive.put s i (number x .I64)) fd cap :=
  live.write lo decl fits (EchoReceive.numberFree ..) (fun _ => ⟨x,rfl⟩)

#print axioms Empty.initial
#print axioms Empty.write
#print axioms Empty.flag
#print axioms Empty.status
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
