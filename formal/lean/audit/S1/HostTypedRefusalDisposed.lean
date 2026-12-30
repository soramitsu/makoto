import HostTypedRefusalCoupled

/-! The decoded closure consumes the shared fields at indices 1 and
    2. Disposal takes those same two fields, rejects a second drop,
    and leaves just the scalar copies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace RefusalFrames


open Raw.Full.SharedHeap.Schedule (View Aligned)
open Mutex.Lifetime.Retire (erase)
variable {obs target : Machine.Obs} {p : Schema.Program} {q w : Node obs}
    {i j k n tag site level minimum slice : Nat} {r t : Pool obs}
    {base : Driver obs} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {name : Nat → Nat}

variable {child : Node obs} {resume : Option Nat → Node obs} {x y : Int}

structure Disposed (x y : Int) : Prop where
  operand : (Closure.loaded (Relay.echo pair x y)) =
    fun i => (EchoShared.values pair.mu pair.atom x y)[i]?
  free : Closure.dispose (Closure.loaded (Relay.echo pair x y))
      (Closure.plan ((Relay.echo pair x y).map Closure.Slot.ty)) =
    some (Closure.remaining (Relay.echo pair x y))
  scalar : Closure.remaining (Relay.echo pair x y) 0 = some (S1.Value.num .i64 x) ∧
    Closure.remaining (Relay.echo pair x y) 3 = some (S1.Value.num .u64 y)
  released : ∀ j, j = 1 ∨ j = 2 →
    Closure.remaining (Relay.echo pair x y) j = none ∧
      dropPlace (Closure.remaining (Relay.echo pair x y)) ⟨j,[]⟩ = none ∧
      S1.operand (Closure.remaining (Relay.echo pair x y)) (.move j) = none
  clear : ∀ j, 4 ≤ j → Closure.remaining (Relay.echo pair x y) j = none

theorem disposed (cap : Capture p q child resume x y) : Disposed x y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,drops⟩ := Closure.verified _ cap.verified
  refine ⟨rfl,drops,⟨rfl,rfl⟩,?_,?_⟩
  · rintro j (rfl|rfl)
    · have live := Closure.linear (xs := Relay.echo pair x y) (i := 1)
        (h := pair.mu) (t := .Refined 2) rfl
      exact ⟨live.2.1,live.2.2.2,live.2.2.1⟩
    have live := Closure.linear (xs := Relay.echo pair x y) (i := 2)
      (h := pair.atom) (t := .Int .U64) rfl
    exact ⟨live.2.1,live.2.2.2,live.2.2.1⟩
  intro j hi
  rw [Closure.remaining,List.getElem?_eq_none (show (Relay.echo pair x y).length ≤ j from hi)]
  rfl

theorem cloned (cap : Capture p q child resume x y) (oracle : Heap.Oracle) :
    EchoShared.cloneArgs (slots q.aux x y) oracle q.data.next =
      some (q.data.next,EchoShared.values pair.mu pair.atom x y,slots q.aux x y) := by
  obtain ⟨held,free,socket,index⟩ := cap.args
  exact EchoShared.collected oracle _ held free socket index

theorem retained (cap : Capture p q child resume x y) :
    q.aux 12 = some (.shared (.mutex 1)) ∧ q.aux 17 = some (.shared (.atomic 2)) ∧
    (resume none).aux 12 = q.aux 12 ∧ (resume none).aux 17 = q.aux 17 ∧
    (resume none).aux 35 = some (.optional none) ∧
    (∀ i, i ≠ 35 → (resume none).aux i = q.aux i) := by
  have memory := (cap.resumed none).1
  rw [memory]
  refine ⟨cap.args.1.1,cap.args.1.2,rfl,rfl,rfl,?_⟩
  intro i ne
  simp [setSlot,ne]

theorem cleared (cap : Capture p q child resume x y) :
    EchoShared.ready q.aux ∧ EchoShared.ready (resume none).aux := by
  rw [(cap.resumed none).1]
  obtain ⟨a,b,c,d⟩ := cap.args.2.1
  exact ⟨⟨a,b,c,d⟩,⟨a,b,c,d⟩⟩

#print axioms disposed
#print axioms cloned
#print axioms retained
#print axioms cleared
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
