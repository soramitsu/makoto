import HostTypedExitWaiting

/-! Once all workers are done, the pending exit is the only step.
    This concerns the final reference ledger. The transition system
    has no pool in its exit state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
namespace ExitFrames

variable {obs : Machine.Obs} {p : Schema.Program} {f : Func}
    {q : Node obs} {r : Pool obs} {s t : S1.Frame} {j : Nat}


variable {base : Driver obs}

theorem Pending.unique (h : Pending p base r q s) (idle : Idle r)
    {dest} (action : Tasks.Step base (.running r) dest) :
    dest = .exit (number 0 .U8) := by
  have act := returned h.parent h.enabled
  cases action with
  | @schedule _ i _ _ _ live fire =>
    by_cases who : i = 1
    · subst i
      cases h.parent.symm.trans live
      rw [act] at fire
      cases fire with
      | exit => rfl
      | finish worker => exact (worker rfl).elim
    exact (idle i _ _ who live).elim

theorem Pending.exhausted (h : Pending p base r q s) (idle : Idle r)
    {dest} (travel : Tasks.Reachable base (.running r) dest) :
    dest = .running r ∨ dest = .exit (number 0 .U8) := by
  induction travel with
  | refl => exact .inl rfl
  | step _ step ih =>
    rcases ih with rfl|rfl
    · exact .inr (h.unique idle step)
    cases step

theorem Pending.lastOwner (h : Pending p base r q s)
    (closing : Closing q.aux) (which : j = 1 ∨ j = 2) :
    ((result r.cells (written r q s)).read j = none ↔ Idle r) ∧
      (WorkerHolds r j ↔ ¬ Idle r) ∧
      ((result r.cells (written r q s)).read j = none →
        ∀ dest, Tasks.Step base (.running r) dest → dest = .exit (number 0 .U8)) := by
  have criterion := h.payment.lastAt closing which
  exact ⟨criterion,h.payment.survivors closing which,
    fun gone _ step => h.unique (criterion.mp gone) step⟩

#print axioms Pending.unique
#print axioms Pending.exhausted
#print axioms Pending.lastOwner
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
