import HostTaskSegmentRenew

/-! Inspect all worker intervals through a given number of parent
    actions. At depth zero, the current interval still has to pass.
    The table predicate only needs to work on the tracked roster. -/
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

variable {good : Mutex.Table → Bool} {keep : Mutex.Table → Prop}

def Inspects (m : Mutex.Machine) (good : Mutex.Table → Bool) :=
  ∀ t, Rounds.Roster t → (good t = true ↔ SoundAt m t)

def inspect (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (good : Mutex.Table → Bool) : Nat → Mutex.Table → Bool
  | 0,r => (tables p b m (room b r) r).all good
  | n+1,r => (tables p b m (room b r) r).all fun t =>
    good t && (successors p b m t).all (inspect p b m good n)

theorem toTables (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r) (hit : t ∈ tables p b m n r) :
    ∃ es, Log m u es t ∧ Rounds.Roster t := by
  obtain ⟨ys,run,_,_⟩ := allListed origin hit
  exact ⟨_,prior.thenRun run,(law.track one (prior.thenRun run)).rows⟩

theorem testEach (origin : Origins p b m) (law : ListenerRules p b m)
    (model : Inspects m good) (one : Single u) (prior : Log m u xs r)
    (invariant : Enumerated p b m keep) (valid : keep r) (depth : Nat) :
    inspect p b m good depth r = true := by
  induction depth generalizing xs r with
  | zero =>
    apply List.all_eq_true.mpr
    intro t hit
    obtain ⟨_,_,roster⟩ := toTables origin law one prior hit
    exact (model t roster).mpr ((renewAll origin).mp (invariant r valid t hit)).1
  | succ n ih =>
    apply List.all_eq_true.mpr
    intro t hit
    obtain ⟨_,run,roster⟩ := toTables origin law one prior hit
    obtain ⟨safe,all⟩ := (renewAll origin).mp (invariant r valid t hit)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(model t roster).mpr safe,List.all_eq_true.mpr ?_⟩
    intro s chosen
    obtain ⟨tag,q,live,fire⟩ := (parentChosen origin).mp chosen
    exact ih (.record run live fire) (all s chosen)


#print axioms toTables
#print axioms testEach
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
