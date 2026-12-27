import EchoParentWorker
import TaskChoiceReady

/-! Choose the resource answer before executing the selected parent.
    The actual task table and the scheduler's freshness cursor determine
    the result. Neither execution nor a successor pool is an assumption. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open HostSpawn Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Schema.Program} {f : Func} {c : Cells} {socket task : Int}
  {up : Store} {b : EchoStart.Body} {sp : Schema.Span}
  {X F : Type} [DecidableEq X] {driver : Tasks.Machine Snapshot X F}
  {r : Tasks.Pool Snapshot X} {root : Tag} {spec : Tasks.Spec Snapshot X}

theorem Fork.choose (h : Fork p c socket task up) (point : EchoStart.Worker p f b sp)
    (dispatcher : driver.dispatch (c.parent socket task) =
      issue (c.parent socket task) (EchoSpawn.request (c.parent socket task) (c.args socket task)))
    (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 (c.parent socket task))) (grant : Bool) :
    ∃ u, Selection.Permitted driver r mainId {grant} ∧
      Selection.select driver r mainId {grant} = some u ∧
      Tasks.Step driver (.running r) (.running u) ∧ Good permits u ∧ u.cells = r.cells ∧
      (if grant then
        u.tasks.next = r.tasks.next + 1 ∧
        (∀ i, Holds permits u i (.worker r.tasks.next 14) ↔ i = mainId) ∧
        ∃ back child, u.tasks.read mainId = some (.live 10 back) ∧
          back.slots 35 = some (.optional (some (.task r.tasks.next))) ∧
          u.tasks.read r.tasks.next = some (.live 14 child) ∧
          Receives p f b sp c socket task child
       else
        u.tasks.next = r.tasks.next ∧ u.tasks.read r.tasks.next = none ∧
        ∃ back, u.tasks.read mainId = some (.live 10 back) ∧
          back.slots 35 = some (.optional none)) := by
  have ready : Selection.Ready r mainId {grant} (driver.dispatch (c.parent socket task)) := by
    rw [dispatcher]
    exact ⟨trivial,trivial⟩
  obtain ⟨u,allowed,choose,ran⟩ := Selection.continues live ready
  obtain ⟨step,stable,same,cases⟩ := h.scheduled point dispatcher good valid live ran
  refine ⟨u,allowed,choose,step,stable,same,?_⟩
  unfold Selection.select at choose
  rw [live] at choose
  change Selection.next driver r mainId 10 {grant} (driver.dispatch (c.parent socket task)) =
    some u at choose
  rw [dispatcher] at choose
  cases grant
  · change some (r.resume _ _ _) = some u at choose
    have tick : u.tasks.next = r.tasks.next := by cases choose; rfl
    rcases cases with no | yes
    · exact no
    · have := yes.1; omega
  · have tick : u.tasks.next = r.tasks.next + 1 := by cases choose; rfl
    rcases cases with no | yes
    · have := no.1; omega
    · exact yes

#print axioms Fork.choose
end Makoto.S1.HostLive.StaticFlow.EchoParent
