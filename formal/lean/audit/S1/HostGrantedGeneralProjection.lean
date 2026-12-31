import HostGrantedGeneralRebase

/-! Exact comparison of all terminal and nonterminal schedules.
    The transport changes observation and cursor fields only. Pool
    cells are retained, as are task numbers, tags and wrappers. -/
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

open Projected.Grant Tasks.Transport
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {obs : Machine.Obs} {a : HostBox.Request obs} {w : Node obs}
    {pick : Profiles.Policy}

variable {target : Machine.Obs}

local notation "startQ" => initialOf a w
local notation "simple" => plain p pick minimum slice worker a
local notation "concrete" => current p pick minimum slice worker a


theorem initialState (f : Node obs → Node target) (q : Node obs) :
    Tasks.Transport.state f (Tasks.initial 10 q : PoolState obs) =
      Tasks.initial 10 (f q) := by
  simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
  rfl

theorem undo (a : HostBox.Request obs) (s : PoolState obs) :
    Tasks.Transport.state (initialOf a) (Tasks.Transport.state (Offset.add a.next) s) =
      Tasks.Transport.state (Observation.node emptyObs) s := by
  cases s with
  | exit | fault => rfl
  | running r =>
    simp only [Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.jobs]
    congr 3
    funext j
    cases r.tasks.read j with
    | none => rfl
    | some thread =>
      cases thread <;> simp only [Option.map_some,Tasks.Transport.thread,initialOf,Offset.lower]

theorem project (ok : Observation.accepts p = true)
    (same : Offset.add a.next (Offset.drop a.next w) = w)
    (t : PoolState emptyObs) :
    Tasks.Reachable simple (Tasks.initial 10 startQ) t ↔
    ∃ s, Tasks.Reachable concrete (Tasks.initial 10 w) s ∧
      Tasks.Transport.state (initialOf a) s = t := by
  let q := Offset.drop a.next w
  have shift : Agrees (Offset.add a.next) (low p pick minimum slice worker a) concrete := shifted
  have lift : Agrees (Observation.node emptyObs) (low p pick minimum slice worker a) simple := retaped ok
  have h : Tasks.Transport.state (Offset.add a.next) (Tasks.initial 10 q : PoolState obs) =
      Tasks.initial 10 w := by rw [initialState,same]
  have f : Tasks.Transport.state (Observation.node emptyObs) (Tasks.initial 10 q : PoolState obs) =
      Tasks.initial 10 startQ := initialState _ _
  rw [← h,← f,Tasks.Transport.reached lift]
  constructor
  · rintro ⟨s,run,rfl⟩
    exact ⟨_,(Tasks.Transport.reached shift).mpr ⟨_,run,rfl⟩,undo a s⟩
  rintro ⟨s,run,rfl⟩
  obtain ⟨r,path,rfl⟩ := (Tasks.Transport.reached shift).mp run
  exact ⟨_,path,(undo a r).symm⟩

theorem pairs (ok : Observation.accepts p = true)
    (same : Offset.add a.next (Offset.drop a.next w) = w)
    (all : Wrappers.Exact concrete w) :
    Wrappers.Exact simple startQ := by
  have shift : Agrees (Offset.add a.next) (low p pick minimum slice worker a) concrete := shifted
  have lift : Agrees (Observation.node emptyObs) (low p pick minimum slice worker a) simple := retaped ok
  have back := (Wrappers.transfer (x := Offset.drop a.next w) shift (fun _ => rfl)).2
  rw [same] at back
  exact (Wrappers.transfer lift (fun _ => rfl)).2.mpr (back.mp all)

#print axioms initialState
#print axioms undo
#print axioms project
#print axioms pairs

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
