import HostGrantedTrackSuffix

/-! Refine a concrete running prefix through the forced publication
    moves. Stops before publication have zero clone allowance. At or
    after publication the same transitions have been recorded using
    the allowance needed at the target cut. -/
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



theorem first (path : Tasks.Reachable d (.running r) (.running t)) :
    t = r ∨ ∃ y, Tasks.Step d (.running r) (.running y) ∧
      Tasks.Reachable d (.running y) (.running t) := by
  rcases Coverage.Transcript.Startup.front path with eq | ⟨y,go,more⟩
  · exact .inl (Tasks.State.running.inj eq)
  cases y with
  | running y => exact .inr ⟨_,go,more⟩
  | fault | exit =>
    rcases Coverage.Transcript.Startup.front more with eq | ⟨z,moved,_⟩
    · contradiction
    cases moved

def Late (d : Driver obs) (w : Node obs) (f : Node obs → Mutex.Start) (o : Heap.Oracle)
    (endpoint : Mutex.Table) (t : Pool obs) :=
  ∃ u, Tasks.Transport.pool f u = endpoint ∧
    Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh (t.tasks.next-2))
      (.running u) (Family.ledger (t.tasks.next-2) []) ∧
    Tasks.Reachable d (.running u) (.running t)

theorem visit {s endpoint : Mutex.Table}
    (bridge : Follows d w m f)
    (stages : Family.Segment m o n s h endpoint)
    (same : tab r = s)
    (size : r.tasks.next = 2)
    (paid : Family.preload m s (List.replicate n (1,false)) = some (endpoint,cs))
    (early : Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh 0) (.running r) h)
    (late : Sweep.Track d (booked f) o 10 w (Projected.Grant.fresh (t.tasks.next-2))
      (.running r) k)
    (total : Sweep.applyAll o k cs = some (Family.ledger (t.tasks.next-2) []))
    (path : Tasks.Reachable d (.running r) (.running t)) :
    At d w f o t ∨ Late d w f o endpoint t := by
  induction stages generalizing r cs k with
  | done =>
    cases paid
    cases total
    exact .inr ⟨_,same,late,path⟩
  | @move n s y endpoint h b held sole effect suffix ih =>
    subst s
    rcases first path with eq | ⟨u,go,more⟩
    · subst t
      left
      have valid := Sweep.conserved (Projected.Grant.valid _) early
      apply conclude _ ((Payload.Inventory.aligned valid.1).mp held)
      rw [size]
      exact early
    have edge := bridge _ _ (Sweep.project early) go
    have eq := Tasks.State.running.inj (sole.2.1 _ edge)
    subst y
    rw [List.replicate_succ,Family.preload,sole.1] at paid
    simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at paid
    obtain ⟨_,ys,tail,rfl,rfl⟩ := paid
    rw [Family.append] at total
    obtain ⟨_,charge,remainder⟩ := Option.bind_eq_some_iff.mp total
    exact ih rfl (sole.2.2.2.trans size) tail (.next early go effect)
      (.next late go charge) remainder more

#print axioms first
#print axioms visit
end Direct

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
