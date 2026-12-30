import HostMixedProgress
import TaskSelectionProgress

/-! At any running state replayed by the concrete task selector,
    all dispatches and lock callbacks are free of faults. The
    entry can return or a permitted next choice succeeds. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

namespace Schedule
open Tasks.Selection
variable {obs : Machine.Obs} {m : Driver obs} {r u : Pool obs}

structure Ready (m : Driver obs) (r : Pool obs) : Prop where
  dispatch : ∀ i tag q, r.tasks.read i = some (.live tag q) →
    ∀ why, m.dispatch q ≠ .fault why
  lock : ∀ i tag q j t call old oracle why, r.tasks.read i = some (.live tag q) →
    m.dispatch q = .withLock j t call → r.cells.read j = some ⟨.mutex,t,old⟩ →
    ¬ call.body old oracle (.error why)
  progress : (∃ tag q v, r.tasks.read Tasks.mainId = some (.live tag q) ∧
    m.dispatch q = .ret v) ∨ ∃ i c u, Permitted m r i c ∧ select m r i c = some u

theorem ready (safe : After m (.running r) (JobSafe m))
    (path : Tasks.Reachable m (.running r) (.running u)) : Ready m u := by
  have clear (why : Raw.Full.Fault) (hit : Tasks.Step m (.running u) (.fault why)) : False :=
    (safe _ (.step path hit)).1 why rfl
  constructor
  · intro i tag q live why fault
    exact clear why (.schedule live (by rw [fault]; exact .fault))
  · intro i tag q j t call old oracle why live take cell fail
    exact clear why (.schedule live (by rw [take]; exact .lockFault cell fail))
  obtain ⟨z,step⟩ := (safe _ path).2 u rfl
  cases z with
  | fault why => exact (clear why step).elim
  | running v =>
    obtain ⟨i,c,permit,ok⟩ := step_iff.mp step
    exact .inr ⟨i,c,v,permit,ok⟩
  | exit v =>
    cases step with
    | @schedule _ i tag q _ live fire =>
      generalize hit : m.dispatch q = act at fire
      cases fire with
      | exit main =>
        subst i
        exact .inl ⟨_,_,_,live,hit⟩

def Replayed (m : Driver obs) (r : Pool obs) :=
  ∀ xs, Allowed m r xs → ∀ u, Tasks.Selection.replay m r xs = some u → Ready m u

theorem replayed (safe : After m (.running r) (JobSafe m)) :
    Replayed m r :=
  fun _ allowed _ ok => ready safe (Tasks.Selection.run allowed ok)

theorem Ready.clear (live : Ready m r) (why : Raw.Full.Fault) :
    ¬ Tasks.Step m (.running r) (.fault why) := by
  intro bad
  cases bad with
  | @schedule _ i tag q _ active fire =>
    generalize hit : m.dispatch q = act at fire
    cases fire with
    | fault => exact live.dispatch i tag q active why hit
    | lockFault found ran => exact live.lock i tag q _ _ _ _ _ _ active hit found ran

theorem Ready.advance (live : Ready m r) :
    ∃ y, Tasks.Step m (.running r) y := by
  rcases live.progress with ⟨tag,q,v,active,done⟩|⟨i,c,u,permit,hit⟩
  · exact ⟨.exit v,.schedule active (by rw [done]; exact .exit rfl)⟩
  exact ⟨.running u,step_iff.mpr ⟨i,c,permit,hit⟩⟩

theorem exactReplay : After m (.running r) (JobSafe m) ↔ Replayed m r := by
  refine ⟨replayed,?_⟩
  intro all
  have visited (u : Pool obs) (path : Tasks.Reachable m (.running r) (.running u)) : Ready m u := by
    obtain ⟨xs,allowed,ok⟩ := reachable_iff.mp path
    exact all xs allowed u ok
  intro z path
  constructor
  · rintro why rfl
    cases path with
    | step prefixRun bad =>
      cases bad with
      | schedule active fire =>
        exact (visited _ prefixRun).clear why (.schedule active fire)
  rintro u rfl
  exact (visited u path).advance

#print axioms exactReplay
#print axioms ready
#print axioms replayed
end Schedule
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
