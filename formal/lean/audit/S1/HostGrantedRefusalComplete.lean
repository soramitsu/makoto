import HostGrantedRefusalTimeBound

/-! One reader for the shared account, both exits, settlement
    deadlines and the uncapped branch without any finite deadline. -/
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


theorem allOracles
    (ok : qualify bs xf xs yf ys prelude depth budget slice n pick minimum =
      some (p,packet,x,y,s,r)) (o : Heap.Oracle) :
    let m := system p pick minimum slice o
    let start := Tasks.initial 10 s.first.before
    Agreed bs p pick minimum slice o s ∧
    (∀ t, Tasks.Reachable m start (.running t) → BalanceAt m o s.first.before t) ∧
    ((∃ v, Tasks.Reachable m start (.exit v)) ↔ ¬ Both o) ∧
    (¬ Both o → Sweep.Safe m policy o Denial.status (Refusal.budget o)
      10 s.first.before (fresh 0)) ∧
    ∀ test k, Tasks.Bound.finishes m test k start ↔
      ¬ Both o ∧ Refusal.budget o ≤ k ∧ test (number 2 .U8) := by
  obtain ⟨pair,inputs⟩ := qualifyIff.mp ok
  obtain ⟨source,account⟩ := everyPrefix pair inputs o
  obtain ⟨exit,settle⟩ := exits pair inputs o
  exact ⟨source,account,exit,settle,deadline pair inputs o⟩

#print axioms allOracles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
