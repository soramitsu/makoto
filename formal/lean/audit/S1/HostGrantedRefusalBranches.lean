import HostGrantedRefusalResidual

/-! All allocation oracles on the same original handoff and heap
    policy. A task exit is reachable exactly on refusal. -/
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


def allInputs (bs : List UInt8) (pick : Profiles.Policy) (minimum slice : Nat) := do
  let (p,s,r) ← uncappedSetup bs pick minimum slice
  guard (Refusal.all p (installed p pick minimum slice) s.first.before)
  return (p,s,r)

theorem branches (hit : allInputs bs pick minimum slice = some (p,s,r)) :
    uncappedSetup bs pick minimum slice = some (p,s,r) ∧
      Refusal.all p (installed p pick minimum slice) s.first.before = true := by
  simp only [allInputs,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,_,ok,_,done,rfl,rfl,rfl⟩ := hit
  exact ⟨ok,done⟩

theorem everyPrefix
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : allInputs bs pick minimum slice = some (p,s,r))
    (o : Heap.Oracle) :
    let m := system p pick minimum slice o
    Agreed bs p pick minimum slice o s ∧
      ∀ t, Tasks.Reachable m (Tasks.initial 10 s.first.before) (.running t) →
        BalanceAt m o s.first.before t := by
  obtain ⟨init,paid⟩ := branches hit
  by_cases both : Both o
  · obtain ⟨yes,balance,_⟩ := uncappedPrefixes ok init both
    exact ⟨yes,balance⟩
  have seen := (extracted (uncappedIff.mp init).1).1
  exact ⟨(releasedPairs ok seen).1,fun _ path => (Refusal.beforeFork paid both path).2⟩

theorem exits
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : allInputs bs pick minimum slice = some (p,s,r))
    (o : Heap.Oracle) :
    let m := system p pick minimum slice o
    let start := Tasks.initial 10 s.first.before
    ((∃ v, Tasks.Reachable m start (.exit v)) ↔ ¬ Both o) ∧
      (¬ Both o → Sweep.Safe m policy o Denial.status (Refusal.budget o)
        10 s.first.before (fresh 0)) := by
  obtain ⟨init,paid⟩ := branches hit
  intro m start
  refine ⟨⟨?_,?_⟩,Refusal.anyRefusal paid⟩
  · rintro ⟨_,exit⟩ both
    exact (noReturn ok init both).1 _ exit
  intro no
  obtain ⟨_,exit,_⟩ := Tasks.Bound.reaches (Refusal.anyRefusal paid no).ends
  exact ⟨_,exit⟩

#print axioms branches
#print axioms everyPrefix
#print axioms exits
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
