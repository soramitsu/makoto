import HostTaskSegmentDecision

/-! After any recorded prefix the same search checks all remaining
    schedules, including branches that were never selected in the log. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

theorem boundedAt (law : ListenerRules p b m) (one : Single u) (prior : Log m u xs r) :
    Bounded m b r := by
  intro t reach es v run quiet
  obtain ⟨_,toT⟩ := Rounds.logExists reach
  exact bounded law one t (prior.thenRun toT).reachable es v run quiet

theorem fromHere (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) ↔
      ∀ n, Segments.test p b m n r = true := by
  constructor
  · intro safe
    obtain ⟨keep,start,inv⟩ := toListRule origin (necessary safe b)
    exact testEach origin law (liveModel origin) one prior inv start
  intro checks
  apply sufficient (boundedAt law one prior)
  refine ⟨fun t => (∃ es, Log m u es t) ∧ Checked p b m (Segments.progress p b m) t,
    ⟨⟨xs,prior⟩,checks⟩,?_⟩
  rintro t ⟨⟨_,path⟩,all⟩ es s run quiet small
  exact lifted origin law (liveModel origin) one path all
    (listedAll origin law one path ⟨es,run,quiet,small⟩)

theorem closedHere (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r) (ok : decideEnd p b m n r = true) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) :=
  (fromHere origin law one prior).mpr (finishes ok)


#print axioms boundedAt
#print axioms fromHere
#print axioms closedHere
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
