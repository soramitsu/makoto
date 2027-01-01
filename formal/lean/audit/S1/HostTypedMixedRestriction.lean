import HostTypedMixedPolicy
import HostTaskGrowth

/-! A replacement can narrow nondeterminism. All its moves must be
    permitted at the reached reference pools, and it must leave an
    enabled move whenever one was available. The two obligations are
    independent. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.Startup

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {m d : Driver obs} {x y : PoolState obs}

/-- Both checks are local to the reference executions, even when the
    replacement has different behavior at unreachable pools. -/
structure Restriction (m d : Driver obs) (x : PoolState obs) : Prop where
  steps : ∀ y, Tasks.Reachable m x y → ∀ z, Tasks.Step d y z → Tasks.Step m y z
  enabled : ∀ r, Tasks.Reachable m x (.running r) →
    (∃ z, Tasks.Step m (.running r) z) → ∃ z, Tasks.Step d (.running r) z

theorem Restriction.reached (h : Restriction m d x) (path : Tasks.Reachable d x y) :
    Tasks.Reachable m x y := by
  induction path with
  | refl => exact .refl
  | step _ go ih => exact .step ih (h.steps _ ih _ go)

theorem Restriction.safe (h : Restriction m d x) (live : After m x (JobSafe m)) :
    After d x (JobSafe d) := by
  intro z path
  have reached := h.reached path
  obtain ⟨clear,next⟩ := live z reached
  refine ⟨clear,?_⟩
  rintro r rfl
  exact h.enabled r reached (next r rfl)

/-- For equal actions on live slots the enabledness condition follows,
    including lock body outcomes and both task creation outcomes. -/
theorem agreeing (arithmetic : m.wrap = d.wrap)
    (keep : ∀ r, Tasks.Reachable m x (.running r) → ∀ i t q,
      r.tasks.read i = some (.live t q) → d.dispatch q = m.dispatch q) :
    Restriction m d x := by
  constructor
  · intro z path out move
    cases move with
    | schedule slot fire =>
      apply Tasks.Step.schedule slot
      rw [keep _ path _ _ _ slot] at fire
      exact Growth.transfer arithmetic.symm fire
  · rintro r path ⟨out,move⟩
    cases move with
    | schedule slot fire =>
      refine ⟨out,Tasks.Step.schedule slot ?_⟩
      rw [keep _ path _ _ _ slot]
      exact Growth.transfer arithmetic fire

variable {bs : List UInt8} {p : Schema.Program} {base drivers : Coverage.Drivers}

def Restricts (bs : List UInt8) (p : Schema.Program) (base drivers : Coverage.Drivers) : Prop :=
  ∀ meaning, Goal.Follows p meaning → ∀ (seen : Machine.Obs) (a : HostBox.Request seen)
    (f : Func) (q : Node seen), @Switch seen meaning bs p a f q →
    Restriction (Constructor.machine p a.budget a.oracle (base seen (inputOf a)))
      (Constructor.machine p a.budget a.oracle (drivers seen (inputOf a))) (Tasks.initial a.fid q)

theorem Live.restrict (live : Live bs p base) (h : Restricts bs p base drivers) :
    Live bs p drivers := by
  intro meaning law seen a f q hit
  exact (h meaning law seen a f q hit).safe (live meaning law seen a f q hit)

#print axioms Restriction.reached
#print axioms Restriction.safe
#print axioms agreeing
#print axioms Live.restrict
end Makoto.S1.Cooperative.Network.Typed.Mixed
