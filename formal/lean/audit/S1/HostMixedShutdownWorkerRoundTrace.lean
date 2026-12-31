import HostMixedShutdownWorkerRoundSessions
import TaskSelectionTrace

/-! Include failed callbacks and terminal actions in the selector.
    From every admitted prefix one may exit, or continue on a
    single coherent infinite execution. No fairness premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

namespace Schedule
open Tasks.Selection.Terminal
variable {obs : Machine.Obs} {m : Driver obs} {r u : Pool obs}
abbrev Pick := Decision Raw.Full.Value Raw.Full.Fault

def Continues (m : Driver obs) (r : Pool obs) :=
  ∃ (decisions : Nat → Pick) (pools : Nat → Pool obs), pools 0 = r ∧
    ∀ n, Ready m (pools n) ∧
      Tasks.Selection.Terminal.Valid m (.running (pools n)) (decisions n) ∧
      runOne m (.running (pools n)) (decisions n) = some (.running (pools (n+1))) ∧
      Replay m (.running r) ((List.range n).map decisions) (.running (pools n))

def Returns (m : Driver obs) (r : Pool obs) :=
  ∃ xs v, Replay m (.running r) xs (.exit v)

theorem unending (safe : Replayed m r) (noExit : ¬ Returns m r) : Continues m r := by
  let State := {u : Pool obs // Tasks.Reachable m (.running r) (.running u)}
  have next (a : State) : ∃ b : State, ∃ d : Pick, Tasks.Selection.Terminal.Valid m (.running a.val) d ∧
      runOne m (.running a.val) d = some (.running b.val) := by
    have live := (Schedule.exactReplay.mpr safe) _ a.property
    obtain ⟨z,step⟩ := live.2 a.val rfl
    have path := Tasks.Reachable.step a.property step
    cases z with
    | fault why => exact ((Schedule.exactReplay.mpr safe _ path).1 why rfl).elim
    | exit v =>
      obtain ⟨xs,ran⟩ := Tasks.Selection.Terminal.exactReplay.mp path
      exact (noExit ⟨xs,v,ran⟩).elim
    | running b => exact ⟨⟨b,path⟩,Tasks.Selection.Terminal.tick.mp step⟩
  let states : Nat → State := Nat.rec ⟨r,.refl⟩ (fun _ a => (next a).choose)
  let decisions := fun n => (next (states n)).choose_spec.choose
  let pools := fun n => (states n).val
  have move (n : Nat) : Tasks.Selection.Terminal.Valid m (.running (pools n)) (decisions n) ∧
      runOne m (.running (pools n)) (decisions n) = some (.running (pools (n+1))) :=
    (next (states n)).choose_spec.choose_spec
  have runs (n : Nat) : Replay m (.running r) ((List.range n).map decisions)
      (.running (pools n)) := by
    induction n with
    | zero => exact empty.mpr rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_singleton]
      exact joins ih (cons.mpr ⟨(move n).1,_,(move n).2,empty.mpr rfl⟩)
  exact ⟨decisions,pools,rfl,fun n =>
    ⟨ready (Schedule.exactReplay.mpr safe) (states n).property,
      (move n).1,(move n).2,runs n⟩⟩

def Last (m : Driver obs) : PoolState obs → Prop
  | .running a => Ready m a ∧ (Returns m a ∨ Continues m a)
  | .exit _ => True
  | .fault _ => False

def TotalTrace (m : Driver obs) (r : Pool obs) :=
  ∀ ds z, Replay m (.running r) ds z → Last m z

theorem totalTrace : TotalTrace m r ↔ Replayed m r := by
  rw [← Schedule.exactReplay]
  constructor
  · intro complete z path
    obtain ⟨ds,ran⟩ := Tasks.Selection.Terminal.exactReplay.mp path
    have result := complete ds z ran
    cases z with
    | running a =>
      change Ready m a ∧ _ at result
      refine ⟨(by intro why h; cases h),?_⟩
      intro y eq
      cases eq
      exact result.1.advance
    | exit v => exact ⟨(by intro why h; cases h),(by intro a h; cases h)⟩
    | fault why => exact False.elim result
  intro safe ds z ran
  have path := Tasks.Selection.Terminal.path ran
  cases z with
  | exit v => exact True.intro
  | fault why => exact (safe _ path).1 why rfl
  | running a =>
    refine ⟨ready safe path,?_⟩
    by_cases ends : Returns m a
    · exact .inl ends
    apply Or.inr
    apply unending _ ends
    apply Schedule.exactReplay.mp
    intro z reach
    obtain ⟨tail,rest⟩ := Tasks.Selection.Terminal.exactReplay.mp reach
    exact safe z (Tasks.Selection.Terminal.path (joins ran rest))

#print axioms unending
#print axioms totalTrace
end Schedule
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
