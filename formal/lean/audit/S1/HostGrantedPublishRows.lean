import HostGrantedTrackRelease

/-! Read the observable allocation cursor, pending counter handle
    and all live wrappers of a lone publishing task. These are
    sufficient to determine its exact ledger changes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Automatic
variable {s t u : Mutex.Table} {a b c d e f : Mutex.Start}
    {n i : Nat} {h k : SharedHeap.State} {cs : List Sweep.Change}


structure Slots where
  index : Nat
  pending : Bool
  ids : List Nat

def slots (q : Mutex.Start) : Slots :=
  ⟨q.data.next,(q.aux 14).isSome,Projected.Grant.policy.view.stack q⟩

def moves (x y : Slots) : List Sweep.Change :=
  let setup : List Sweep.Change := match x.index,y.index with
    | 0,1 => [.allocate 9 (.Move 0)]
    | 1,2 => [.bind 9 12,.allocate 14 (.Move 1)]
    | _,_ => []
  let bind : List Sweep.Change := if x.pending && !y.pending then [.bind 14 17] else []
  setup ++ bind

def Owned (s : Mutex.Table) (a : Mutex.Start) :=
  Only s a ∧ s.tasks.next = 2

theorem effects (fromS : Owned s a) (toT : Owned t b) :
    Projected.Grant.policy.changes s t = moves (slots a) (slots b) := by
  have blank : s.tasks.read 0 = none := fromS.1.2 _ (by decide)
  simp only [Projected.Grant.policy,Projected.Grant.changes,Projected.Denial.rules,Projected.Denial.cursor,
    Projected.Grant.waiting,fromS.1.1,toT.1.1,fromS.2,toT.2,moves,slots]
  rw [show List.range 2 = [0,1] by rfl]
  simp only [List.flatMap_cons,blank,fromS.1.1,List.flatMap_nil]
  simp
  rfl

theorem inventory (alone : Owned s a) :
    Payload.Inventory.inspect Projected.Grant.policy.view Projected.Grant.policy.read s =
      (slots a).ids := by
  have blank : s.tasks.read 0 = none := alone.1.2 _ (by decide)
  rw [Payload.Inventory.inspect]
  have inert : Payload.Inventory.entries (Payload.held Projected.Grant.policy.read) s.cells = [] := by
    unfold Payload.Inventory.entries
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    cases s.cells.read j <;> rfl
  rw [inert,List.append_nil]
  simp only [Payload.Inventory.entries,alone.2,
    show List.range 2 = [0,1] by rfl,List.flatMap_cons,blank,alone.1.1,List.flatMap_nil,
    View.ids,List.nil_append, List.append_nil]
  rfl

theorem scanned (alone : Owned s a) (ready : slots a = ⟨2,false,[101,102]⟩) :
    Family.scan s = true := by
  have blank : s.tasks.read 0 = none := alone.1.2 _ (by decide)
  simp only [slots,Slots.mk.injEq] at ready
  simp [Family.scan,alone.2,show List.range 2 = [0,1] by rfl,blank,alone.1.1,
    Family.leader,Projected.Denial.cursor,Projected.Grant.waiting,Family.holds,
    ready.1,ready.2.1,ready.2.2]

#print axioms effects
#print axioms inventory
#print axioms scanned
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
