import HostGrantedTrackInventory

/-! Follow an arbitrary concrete interleaving past the last bind,
    choosing enough clone slots for precisely the jobs issued by
    this prefix. Every spawn and return uses the original step. -/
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



theorem extend
    (bridge : Follows d w m f)
    (prior : Tasks.Reachable d (Tasks.initial 10 w) (.running r))
    (known : Family.Recorded (tab r)) (lawful : Family.Stable m (tab r))
    (size : r.tasks.next = 2)
    (seeded : Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh extra)
      (.running r) (Family.ledger extra []))
    (path : Tasks.Reachable d (.running r) (.running t))
    (room : t.tasks.next ≤ extra+2) :
    Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh extra) (.running t)
      (Family.ledger extra (Family.workers (tab t))) := by
  generalize eq : Tasks.State.running t = x at path
  induction path generalizing t with
  | refl =>
    cases eq
    have base := Family.checked known (lawful _ .refl)
    rw [Family.empty base size]
    exact seeded
  | @step y z route go ih =>
    subst z
    cases go with
    | schedule active fire =>
      have edge := bridge _ _ (append prior route) (.schedule active fire)
      have before := Family.ready known lawful (bridge.path prior route)
      have after := Family.ready known lawful (.step (bridge.path prior route) edge)
      have capacity := Nat.le_trans (Family.advances before.last edge) room
      exact .next (ih capacity rfl) (.schedule active fire)
        (Family.transition before.last after.last edge room)

theorem finish
    (bridge : Follows d w m f)
    (known : Family.Recorded (tab r)) (lawful : Family.Stable m (tab r))
    (size : r.tasks.next = 2)
    (seeded : Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh (t.tasks.next-2))
      (.running r) (Family.ledger (t.tasks.next-2) []))
    (path : Tasks.Reachable d (.running r) (.running t)) :
    At d w f o t := by
  have prior := Sweep.project seeded
  have room : t.tasks.next ≤ t.tasks.next-2+2 := by omega
  have lifted := extend bridge prior known lawful size seeded path room
  have route := Family.ready known lawful (bridge.path prior path)
  exact conclude lifted (Family.account route size room o).2.2.1

#print axioms extend
#print axioms finish
end Direct

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
