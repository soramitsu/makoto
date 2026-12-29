import HostTaskSegmentComplete

/-! The finite list checks the same condition as every worker log.
    Strengthen the invariant with reachability for completeness of
    the enumeration. Terminal faults are still checked at every entry. -/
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

def Enumerated (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (keep : Mutex.Table → Prop) :=
  ∀ t, keep t → ∀ s ∈ tables p b m (room b t) t, Ready m keep s

def ByList (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  ∃ keep, keep r ∧ Enumerated p b m keep

theorem toListRule (origin : Origins p b m) (h : ByParent m b r) : ByList p b m r := by
  obtain ⟨keep,start,law⟩ := h
  refine ⟨keep,start,?_⟩
  intro t valid u seen
  obtain ⟨es,run,quiet,small⟩ := allListed origin seen
  exact law t valid es u run quiet small

theorem fromListRule (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single r) (h : ByList p b m r) : ByParent m b r := by
  obtain ⟨keep,start,check⟩ := h
  refine ⟨fun t => keep t ∧ Tasks.Reachable m (.running r) (.running t),⟨start,.refl⟩,?_⟩
  intro t valid es s run quiet small
  obtain ⟨ys,prior⟩ := Rounds.logExists valid.2
  have seen := listedAll origin law one prior (t := s) ⟨es,run,quiet,small⟩
  have next := check t valid.1 s seen
  refine ⟨next.enabled,next.noFault,?_⟩
  intro tag w u live fire
  exact ⟨next.renew _ _ _ live fire,.step (prior.thenRun run).reachable (.schedule live fire)⟩

theorem listRule (origin : Origins p b m) (law : ListenerRules p b m) (one : Single r) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) ↔ ByList p b m r :=
  (parentRule law one).trans ⟨toListRule origin,fromListRule origin law one⟩


#print axioms toListRule
#print axioms fromListRule
#print axioms listRule
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
