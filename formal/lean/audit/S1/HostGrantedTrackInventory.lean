import HostGrantedTrackStep

/-! Lift the granted policy to concrete task nodes by reading
    the original inventories under the cursor map. Neither the cell
    table nor the array of task numbers changes. -/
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
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant Tasks.Transport
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {obs : Machine.Obs} {a : HostBox.Request obs} {w : Node obs}
    {pick : Profiles.Policy}

variable {target : Machine.Obs}

local notation "startQ" => initialOf a w
local notation "simple" => plain p pick minimum slice worker a
local notation "concrete" => current p pick minimum slice worker a

open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Direct
variable {d : Driver obs} {f : Node obs → Mutex.Start}
    {r t u : Pool obs} {h k l : SharedHeap.State}
    {n extra : Nat} {cs : List Sweep.Change}

local notation "tab" => Tasks.Transport.pool f



def booked (f : Node obs → Mutex.Start) : Sweep.Policy (Node obs) Raw.Full.Value where
  view := ⟨fun q => Projected.Grant.policy.view.stack (f q),Projected.Grant.policy.view.result⟩
  read := Projected.Grant.policy.read
  release := Projected.Grant.policy.release
  changes r t := Projected.Grant.policy.changes (Tasks.Transport.pool f r) (Tasks.Transport.pool f t)

theorem inventory (r : Pool obs) (f : Node obs → Mutex.Start) :
    Payload.Inventory.inspect (booked f).view (booked f).read r =
      Payload.Inventory.inspect Projected.Grant.policy.view Projected.Grant.policy.read (Tasks.Transport.pool f r) := by
  simp only [Payload.Inventory.inspect,Payload.Inventory.entries,Tasks.Transport.pool,
    Tasks.Transport.jobs]
  congr 2
  funext i
  cases r.tasks.read i with
  | none => rfl
  | some thread => cases thread <;> rfl

theorem holds (owned : Payload.Holds Projected.Grant.policy.view Projected.Grant.policy.read h (tab t)) :
    Payload.Holds (booked f).view (booked f).read h t := by
  apply (Payload.Inventory.aligned owned.1).mp
  unfold Payload.Inventory.balanced
  rw [inventory]
  exact (Payload.Inventory.aligned owned.1).mpr owned

def At (d : Driver obs) (w : Node obs) (f : Node obs → Mutex.Start)
    (o : Heap.Oracle) (t : Pool obs) :=
  let start := Projected.Grant.fresh (t.tasks.next-2)
  let c := booked f
  ∃ s, Sweep.Track d c o 10 w start (.running t) s ∧
    SharedHeap.Kept start s ∧ Payload.Holds c.view c.read s t ∧
    ∀ order, order.Perm s.roots → ∃ u, Sweep.run s order = some u ∧
      Sweep.Closed s u ∧ SharedHeap.Balance s u
        (Payload.Inventory.inspect c.view c.read t) []

theorem conclude
    (path : Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh (t.tasks.next-2))
      (.running t) h)
    (owned : Payload.Holds Projected.Grant.policy.view Projected.Grant.policy.read h (tab t)) :
    At d w f o t := by
  have seen := holds owned
  exact ⟨_,path,Sweep.conserved (Projected.Grant.valid _) path,seen,
    fun _ order => Sweep.drain seen order⟩

#print axioms inventory
#print axioms holds
#print axioms conclude
end Direct

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
