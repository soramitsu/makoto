import HostTaskSegmentNext
import HostTaskSegmentComplete

/-! A table passes when some task can step and no task can fault.
    This decides two of the three readiness conditions over all
    worker prefixes. Parent renewal is a separate obligation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
open Mutex (Start)
open Mutex.Accept
open Mutex.Accept.Continuous.Signal (Origins)
open Constructor.Entry.Dispatch.Rules.Levels
open Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {m : Mutex.Machine} {r : Mutex.Table}

open Mutex.Accept.Continuous.Duration
open Rounds (Log)

def enabled (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  (moves p b m r).any (fun xs => !xs.isEmpty)

def faultFree (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  (moves p b m r).any (fun xs => xs.all clean)

def progress (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  (moves p b m r).any (fun xs => !xs.isEmpty && xs.all clean)

theorem enabled_iff (origin : Origins p b m) (rows : Rounds.Roster r) :
    enabled p b m r = true ↔ ∃ z, Tasks.Step m (.running r) z := by
  obtain ⟨_,found,steps⟩ := issued origin rows
  rw [enabled,found]
  exact active_iff steps

theorem faultFree_iff (origin : Origins p b m) (rows : Rounds.Roster r) :
    faultFree p b m r = true ↔ ∀ why, ¬ Tasks.Step m (.running r) (.fault why) := by
  obtain ⟨_,found,steps⟩ := issued origin rows
  rw [faultFree,found]
  exact clean_iff steps

theorem progress_iff (origin : Origins p b m) (rows : Rounds.Roster r) :
    progress p b m r = true ↔
      (∃ z, Tasks.Step m (.running r) z) ∧ ∀ why, ¬ Tasks.Step m (.running r) (.fault why) := by
  obtain ⟨_,found,steps⟩ := issued origin rows
  rw [progress,found,Option.any_some,Bool.and_eq_true]
  exact and_congr (active_iff steps) (clean_iff steps)

def intervalProgress (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (n : Nat) (r : Mutex.Table) := (tables p b m n r).all (progress p b m)

theorem intervalProgress_iff {u : Mutex.Table} {xs : Events} {n : Nat}
    (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r) :
    intervalProgress p b m n r = true ↔
      ∀ t, Between m r n t → (∃ z, Tasks.Step m (.running t) z) ∧
        ∀ why, ¬ Tasks.Step m (.running t) (.fault why) := by
  rw [intervalProgress,List.all_eq_true]
  have rows (t) (hit : t ∈ tables p b m n r) : Rounds.Roster t := by
    obtain ⟨_,path,_,_⟩ := allListed origin hit
    exact (law.track one (prior.thenRun path)).rows
  constructor
  · intro all t run
    have hit := listedAll origin law one prior run
    exact (progress_iff origin (rows t hit)).mp (all t hit)
  intro all t hit
  exact (progress_iff origin (rows t hit)).mpr (all t (allListed origin hit))

#print axioms enabled_iff
#print axioms faultFree_iff
#print axioms progress_iff
#print axioms intervalProgress_iff
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
