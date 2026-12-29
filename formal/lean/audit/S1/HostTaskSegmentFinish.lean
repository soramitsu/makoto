import HostTaskSegmentDepth

/-! A closed search cannot stop at a live continuation. The zero
    budget always refuses, including when a shallower prefix passed. -/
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

variable {good : Mutex.Table → Bool}

def finish (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (good : Mutex.Table → Bool) : Nat → Mutex.Table → Bool
  | 0,_ => false
  | n+1,r => (tables p b m (room b r) r).all fun t =>
    good t && (successors p b m t).all (finish p b m good n)

theorem finishes (done : finish p b m good n r = true) :
    Checked p b m good r := by
  induction n generalizing r with
  | zero => contradiction
  | succ n ih =>
    rw [finish,List.all_eq_true] at done
    intro depth
    cases depth with
    | zero =>
      apply List.all_eq_true.mpr
      exact fun t hit => (Bool.and_eq_true_iff.mp (done t hit)).1
    | succ d =>
      apply List.all_eq_true.mpr
      intro t hit
      obtain ⟨now,next⟩ := Bool.and_eq_true_iff.mp (done t hit)
      exact Bool.and_eq_true_iff.mpr ⟨now,List.all_eq_true.mpr fun s chosen =>
        ih (List.all_eq_true.mp next s chosen) d⟩

theorem safeEnd (origin : Origins p b m) (law : ListenerRules p b m)
    (model : Inspects m good) (one : Single r) (done : finish p b m good n r = true) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) :=
  (everyDepth origin law model one).mpr (finishes done)


#print axioms finishes
#print axioms safeEnd
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
