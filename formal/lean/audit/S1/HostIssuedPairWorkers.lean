import HostIssuedPairSystem

/-! A live worker holds exactly the two issued wrappers, from
    its birth through the final dispatch. A dispatch of another task
    can introduce a worker only by appending a new table entry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
open Workers.Frames
open Duration.IssuedPair
namespace Wrappers

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
def Tracked : Slot → Prop
  | some (.live _ q) => Owns q
  | _ => True

theorem present (h : ExactPair v) : Owns v := by
  let aux : Makoto.S1.Frame := fun i =>
    if i = 1 then some (.shared (.mutex 1)) else
    if i = 2 then some (.shared (.atomic 2)) else none
  have same : v.aux = aux := by
    funext i
    unfold aux
    split
    · subst i; exact h.1.1
    split
    · subst i; exact h.1.2
    exact h.2 _ (by assumption) (by assumption)
  change ((List.range 48).flatMap fun j => Mutex.Lifetime.refs (100 + ·) (v.aux j)) = _
  rw [same]
  rfl

theorem retained {slot : Slot} (h : Moved p slot) : Tracked slot := by
  rcases h with rfl|⟨_,rfl,_,pair,_⟩
  · trivial
  exact present pair

theorem unchanged {act : Mutex.Act} (old : Tracked (r.tasks.read j))
    (fresh : Supplies act) (away : j ≠ i)
    (fire : Tasks.Fire m r i tag act (.running t)) : Tracked (t.tasks.read j) := by
  cases fire with
  | @spawnYes ty child k =>
    by_cases newSlot : j = r.tasks.next
    · subst j
      simpa [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,Tracked,Supplies] using fresh
    simpa only [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,if_neg newSlot,
      if_neg away] using old
  | join =>
    simp only [Tasks.Pool.resume,Tasks.Table.put,if_neg away]
    split <;> first | exact old | trivial
  | _ => simpa only [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,if_neg away] using old

#print axioms present
#print axioms retained
#print axioms unchanged
end Wrappers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
