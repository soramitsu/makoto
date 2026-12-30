import HostMixedShutdownJointOrigin
import HostTaskVariableContinue

/-! The installed listener can restore the parent before falling back
    to a renewable clock. Neither restoration nor shutdown issues a
    child. A fresh or continuing worker bypasses the caller's wrappers. -/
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

open Duration (ListenerRules Issues enable withWaiter)
open Listener.Configured (shutdown restore finishAt)

theorem returnIssues (base : Issues p v (m.dispatch v)) :
    Issues p v ((OptionStep.returning p level minimum slice worker m).dispatch v) := by
  have checked : Issues p v ((enable p worker m).dispatch v) := by
    rcases Duration.possible v p worker m with same|⟨_,_,act,_⟩
    · rw [same]; exact base
    rw [act]
    exact ⟨trivial,trivial⟩
  have again : Issues p v
      ((Listener.Configured.repeatAt p level minimum slice (enable p worker m)).dispatch v) := by
    cases hit : restore p (time level minimum slice v) v with
    | none => simpa only [Listener.Configured.repeatAt,hit,Option.getD_none] using checked
    | some act =>
      simp only [Listener.Configured.repeatAt,hit,Option.getD_some]
      exact Duration.ordinaryIssue (Listener.Configured.quiet (.inr hit))
  unfold OptionStep.returning finishAt
  dsimp only
  split
  · cases hit : shutdown p (time level minimum slice v) v with
    | none => exact again
    | some act => exact Duration.ordinaryIssue (Listener.Configured.quiet (.inl hit))
  exact again

theorem issued (v : Mutex.Start) :
    Issues p v ((PoolCounter.installed p service level minimum slice worker caller o).dispatch v) := by
  have valid : Issues p v ((Clock.renew p service minimum slice worker).dispatch v) :=
    ⟨Duration.checkedSupply (a := recap service (Clock.allowedUntil minimum slice v)),
      (Clock.renewRules p service minimum slice worker).birth v⟩
  have pass := returnIssues (level := level) (minimum := minimum) (slice := slice)
    (worker := worker) valid
  simp only [PoolCounter.installed,FirstPair.machineAt,OptionStep.route,Constructor.machine,
    Constructor.driver,Constructor.fallback,Listener.Configured.install,Listener.Configured.service]
  repeat' first | exact pass | exact ⟨trivial,trivial⟩ | split
  exact Duration.configuredChild (Listener.Configured.sent (by assumption))

theorem rules (code : Duration.layout p = true) (entry : Duration.clearEntry p = true) :
    ListenerRules p worker (PoolCounter.installed p service level minimum slice worker caller o) := by
  have law := (Duration.waiterRules (a := service) (depth := level) (minimum := minimum)
    (slice := slice) (b := worker) (k := 0) (o := o) code entry).enableWorker
  refine ⟨code,entry,?_,?_,issued⟩
  · intro q fresh
    obtain ⟨actor,clear⟩ := fresh.initial entry
    have other : q.ctrl.live.fid ≠ 10 := by rw [actor]; decide
    have first := law.first q fresh
    simp only [PoolCounter.installed,FirstPair.machineAt,OptionStep.route,enable,withWaiter,
      Listener.transparent clear,Listener.Configured.workerAt other,OptionStep.returning,
      Listener.Configured.untouched other] at first ⊢
    exact first
  intro q run
  have other : q.ctrl.live.fid ≠ 10 := by rw [run.actor]; decide
  have old := Duration.noNew code run.actor (recap service 0).budget
  have new := Duration.noNew code run.actor caller
  have later := law.later q run
  simp only [PoolCounter.installed,FirstPair.machineAt,OptionStep.route,enable,withWaiter,
    Constructor.machine,Constructor.driver,Constructor.fallback,old.1,old.2,new.1,new.2,
    Listener.Configured.workerAt other,OptionStep.returning,Listener.Configured.untouched other]
    at later ⊢
  exact later

#print axioms returnIssues
#print axioms issued
#print axioms rules
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
