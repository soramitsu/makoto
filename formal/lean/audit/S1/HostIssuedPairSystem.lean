import HostIssuedPairDispatch

/-! Preserve the exact pair through the renewable driver, including
    dispatches made after a clock refresh or a wake. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

open Duration (enable)
namespace Wrappers
open Duration.IssuedPair
open Listener.Configured (shutdown restore finishAt)

theorem quiet {act : Mutex.Act} (h : Dispatch.Rules.Levels.Rounds.NoForkOrJoin act) : Supplies act := by
  cases act <;> first | contradiction | trivial

theorem returnIssues (base : Supplies (m.dispatch v)) :
    Supplies ((OptionStep.returning p level minimum slice worker m).dispatch v) := by
  have checked : Supplies ((enable p worker m).dispatch v) := by
    rcases Duration.possible v p worker m with same|⟨_,_,act,_⟩
    · rw [same]; exact base
    rw [act]
    exact trivial
  have again : Supplies
      ((Listener.Configured.repeatAt p level minimum slice (enable p worker m)).dispatch v) := by
    cases hit : restore p (time level minimum slice v) v with
    | none => simpa only [Listener.Configured.repeatAt,hit,Option.getD_none] using checked
    | some act =>
      simp only [Listener.Configured.repeatAt,hit,Option.getD_some]
      exact quiet (Listener.Configured.quiet (.inr hit))
  unfold OptionStep.returning finishAt
  dsimp only
  split
  · cases hit : shutdown p (time level minimum slice v) v with
    | none => exact again
    | some act => exact quiet (Listener.Configured.quiet (.inl hit))
  exact again

theorem issued (v : Mutex.Start) :
    Supplies ((PoolCounter.installed p service level minimum slice worker caller o).dispatch v) := by
  have valid : Supplies ((Clock.renew p service minimum slice worker).dispatch v) :=
    checkedSupply (a := recap service (Clock.allowedUntil minimum slice v))
  have pass := returnIssues (p := p) (level := level) (minimum := minimum) (slice := slice)
    (worker := worker) valid
  simp only [PoolCounter.installed,FirstPair.machineAt,OptionStep.route,Constructor.machine,
    Constructor.driver,Constructor.fallback,Listener.Configured.install,Listener.Configured.service]
  repeat' first | exact pass | exact trivial | split
  exact configuredChild (Listener.Configured.sent (by assumption))

theorem system (q : Mutex.Start) :
    Supplies ((Workers.Frames.system p service level minimum slice worker caller o).dispatch q) := by
  simp only [Workers.Frames.system,Interrupt.driver,Interrupt.action]
  split
  · unfold Interrupt.receive Interrupt.checked
    split <;> trivial
  unfold Signal.action
  split
  · split <;> trivial
  exact issued q

#print axioms quiet
#print axioms returnIssues
#print axioms issued
#print axioms system
end Wrappers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
