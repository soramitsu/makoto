import HostGrantedStreamMetered

/-! A fair continuation in the original task semantics, starting
    at any running cut. The account is checked on the same mapped tables. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated


variable {xf yf prelude : Bytes} {xs ys : List Bytes} {n : Nat} {x y : Ofuda.Files.Ledger}


open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Handles
variable {obs : Machine.Obs} {a : HostBox.Request obs} {v : Node obs}

local notation "issue" => WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
  some (p,packet,[10],x,y,10)
local notation "original" => Metered.current p pick minimum slice Raw.EchoBudget.worker a
local notation "handed" => Tasks.initial 10 v

theorem everyService (ok : issue)
    (hit : Dispatch.read bs a = .handoff v)
    (ready : Metered.inspect p pick minimum slice a v = some r)
    {u : Pool obs} (path : Tasks.Reachable original handed (.running u)) :
    ∃ states choose, Tasks.Fair.Schedule original u states choose ∧
      Tasks.Fair.WeaklyFair original states choose ∧
      ∀ k, BalanceAt (Metered.plain p pick minimum slice Raw.EchoBudget.worker a)
        (Metered.answers (Metered.relativeRequest a) (Metered.renew pick a) (Metered.initialOf a v))
        (Metered.initialOf a v) (Tasks.Transport.pool (Metered.initialOf a) (states k)) := by
  have live := liveAt ok hit ready
  obtain ⟨states,choose,schedule,fair⟩ := live.schedule path
  have covers := (Metered.allCuts ok hit ready).2.2
  exact ⟨_,_,schedule,fair,fun k => covers _ (schedule.reached path k)⟩

#print axioms everyService
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
