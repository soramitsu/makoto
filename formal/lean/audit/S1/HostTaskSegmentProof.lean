import HostTaskSegmentBound

/-! Reduce arbitrary schedules to a condition at each return of
    control to the parent. The invariant can forget the states between
    such returns. Each checked interval includes the empty one. -/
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

variable {keep : Mutex.Table → Prop}

def ByParent (m : Mutex.Machine) (b : Raw.Budget) (r : Mutex.Table) :=
  ∃ keep, keep r ∧ Valid m b keep

theorem necessary (safe : Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r)) (b : Raw.Budget) :
    ByParent m b r := by
  refine ⟨fun t => Coverage.Transcript.Startup.Offset.Alone.Safe m (.running t),safe,?_⟩
  intro t prior ys u ran _ _
  have continued : Coverage.Transcript.Startup.Offset.Alone.Safe m (.running u) := Coverage.Transcript.Startup.later ran.reachable prior
  refine ⟨(continued _ .refl).2 u rfl,?_,?_⟩
  · intro why step
    exact (continued _ (.step .refl step)).1 why rfl
  · intro tag w s live fire
    exact Coverage.Transcript.Startup.later (.step .refl (.schedule live fire)) continued

theorem sufficient (budget : Bounded m b r) (checked : ByParent m b r) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) := by
  obtain ⟨keep,start,law⟩ := checked
  intro z path
  constructor
  · rintro why rfl
    cases path with
    | step prior move =>
      cases move with
      | schedule live fire =>
        exact (Segments.ready budget start law prior).noFault why (.schedule live fire)
  rintro t rfl
  exact (Segments.ready budget start law path).enabled

theorem parentRule (law : ListenerRules p b m) (one : Single r) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) ↔ ByParent m b r :=
  ⟨fun x => necessary x b,sufficient (bounded law one)⟩

theorem initial (law : ListenerRules p b m) (q : Start) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (Tasks.initial 10 q) ↔ ByParent m b (freshPool q) :=
  parentRule law (Single.start q)


#print axioms necessary
#print axioms sufficient
#print axioms parentRule
#print axioms initial
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
