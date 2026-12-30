import HostGrantedTrackPrefix

/-! Every interleaving uses the same validated publication changes.
    Each prefix has its own ledger with the precise allowance for
    all jobs created by that cut. -/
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



theorem all {s : Mutex.Table}
    (bridge : Follows d w m f)
    (hit : Family.PublicationCheck.check m (f w) = some s)
    (paid : Projected.Grant.Both o) (lawful : Family.Stable m s)
    (path : Tasks.Reachable d (Tasks.initial 10 w) (.running t)) :
    At d w f o t := by
  obtain ⟨setup,stages⟩ := Family.PublicationCheck.checked hit paid
  obtain ⟨known,_,size,_⟩ := Family.opened setup paid
  have load : Family.preload m (Mutex.initial (f w)) (List.replicate 6 (1,false)) =
      some (s,Family.installs) := by
    simp only [Family.setup,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Static.guarded,Option.pure_def,Option.some.injEq,Bool.and_eq_true] at setup
    obtain ⟨_,cs,read,_,⟨⟨sel,_⟩,_⟩,rfl⟩ := setup
    rw [Family.recognized sel] at read
    exact read
  rcases visit bridge stages (initialPool f w) rfl load .start .start
      (Family.install (t.tasks.next-2) paid) path with early | ⟨u,same,ready,more⟩
  · exact early
  subst s
  exact finish bridge known lawful size ready more

theorem nativeStack (a : HostBox.Request obs) (w : Node obs) :
    (booked (initialOf a)).view.stack w =
      (List.range 48).flatMap (fun j => Mutex.Lifetime.refs (100 + ·) (w.aux j)) := by
  rfl

#print axioms all
#print axioms nativeStack
end Direct

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
