import HostGrantedGeneralRelease

/-! Every actual task step out of a reachable request projects to
    a step of the normalized reference service. In particular the
    ledger will follow the same path, including any worker choices. -/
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



def Follows (d : Driver obs) (w : Node obs) (m : Mutex.Machine)
    (f : Node obs → Mutex.Start) :=
  ∀ r t, Tasks.Reachable d (Tasks.initial 10 w) (.running r) →
    Tasks.Step d (.running r) (.running t) →
    Tasks.Step m (.running (Tasks.Transport.pool f r)) (.running (Tasks.Transport.pool f t))

theorem follows (ok : Observation.accepts p = true)
    (same : Offset.add a.next (Offset.drop a.next w) = w) :
    Follows concrete w simple (initialOf a) := by
  let q := Offset.drop a.next w
  have shift : Agrees (Offset.add a.next) (low p pick minimum slice worker a) concrete := shifted
  have lift : Agrees (Observation.node emptyObs) (low p pick minimum slice worker a) simple := retaped ok
  have h : Tasks.Transport.state (Offset.add a.next) (Tasks.initial 10 q : PoolState obs) =
      Tasks.initial 10 w := by rw [initialState,same]
  intro r t prior go
  have edge : Tasks.Step simple
      (Tasks.Transport.state (initialOf a) (.running r))
      (Tasks.Transport.state (initialOf a) (.running t)) := by
    rw [← h] at prior
    obtain ⟨s,_,atStart⟩ := (Tasks.Transport.reached shift).mp prior
    rw [← atStart] at go ⊢
    obtain ⟨u,run,atEnd⟩ := (Tasks.Transport.steps shift).mp go
    rw [← atEnd,undo,undo]
    exact (Tasks.Transport.steps lift).mpr ⟨_,run,rfl⟩
  exact edge

def boot (w : Node obs) : Pool obs :=
  ⟨Tasks.Table.empty.push (.live 10 w),Tasks.Table.empty⟩

theorem append {x y z : PoolState obs}
    (first : Tasks.Reachable d x y)
    (last : Tasks.Reachable d y z) : Tasks.Reachable d x z := by
  induction last with
  | refl => exact first
  | step _ go ih => exact .step ih go

theorem initialPool (f : Node obs → Mutex.Start) (w : Node obs) :
    Tasks.Transport.pool f (boot w) = Mutex.initial (f w) := by
  exact Tasks.State.running.inj (initialState f w)

theorem Follows.path (bridge : Follows d w m f)
    (prior : Tasks.Reachable d (Tasks.initial 10 w) (.running r))
    (more : Tasks.Reachable d (.running r) (.running t)) :
    Tasks.Reachable m (.running (tab r)) (.running (tab t)) := by
  generalize eq : Tasks.State.running t = x at more
  induction more generalizing t with
  | refl => cases eq; exact .refl
  | @step y z path go ih =>
    subst z
    cases go with
    | schedule active fire =>
      exact .step (ih rfl) (bridge _ _ (append prior path) (.schedule active fire))

#print axioms follows
#print axioms append
#print axioms initialPool
#print axioms Follows.path
end Direct

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
