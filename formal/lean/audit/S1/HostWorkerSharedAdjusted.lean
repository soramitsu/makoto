import HostWorkerSharedChecked
import HostMixedShutdownJointInterruptOrdinary

/-! At the fetch-add continuation the adjusted driver returns the
    worker unit in either branch. The raw driver still rejects the
    notifying branch. The wake metadata is recorded separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {m : Mutex.Machine} {i level minimum slice : Nat} {r : Table} {k : Start}

theorem Retirement.adjusted (h : Retirement p b k y) (law : ListenerRules p b m)
    (actor : k.ctrl.live.fid = 7) (waiter : y = 0 ∨ y = 1) :
    (Interrupt.driver p level minimum slice b m).dispatch k = .ret Raw.Full.unit := by
  have clear : Listener.Positive.park p (Listener.Configured.time level minimum slice k) k = none := by
    cases parked : Listener.Positive.park p (Listener.Configured.time level minimum slice k) k with
    | none => rfl
    | some c =>
      have fid := (Interrupt.selected parked).1
      omega
  simp only [Interrupt.driver,Interrupt.action,clear,Option.isSome_none,Bool.false_eq_true,if_false]
  rcases waiter with zero|one
  · rw [((h m law).1 zero).1]
    rfl
  obtain ⟨invalid,⟨_,_,sent⟩,_⟩ := (h m law).2 one
  simp [Signal.action,invalid,sent]

theorem Retirement.scheduled (h : Retirement p b k y) (law : ListenerRules p b m)
    (actor : k.ctrl.live.fid = 7) (waiter : y = 0 ∨ y = 1)
    (child : i ≠ 1) (live : r.tasks.read i = some (.live 14 k)) :
    let d := Interrupt.driver p level minimum slice b m
    (∀ out, Tasks.Fire d r i 14 (d.dispatch k) out ↔ out = .running (Signal.done r i)) ∧
      Tasks.Step d (.running r) (.running (Signal.done r i)) ∧
      (Signal.done r i).tasks.read i = some (.done 14 Raw.Full.unit) ∧
      (∀ j, j ≠ i → (Signal.done r i).tasks.read j = r.tasks.read j) ∧
      (Signal.done r i).cells = r.cells := by
  intro d
  have go : d.dispatch k = .ret Raw.Full.unit := h.adjusted law actor waiter
  have fire : Tasks.Fire d r i 14 (d.dispatch k) (.running (Signal.done r i)) := by
    rw [go]
    exact .finish child
  refine ⟨?_,.schedule live fire,?_,?_,rfl⟩
  · intro out
    constructor
    · rw [go]
      intro step
      cases step with
      | exit entry => exact False.elim (child entry)
      | finish => rfl
    rintro rfl
    exact fire
  · simp [Signal.done,Tasks.Table.put]
  intro j ne
  simp [Signal.done,Tasks.Table.put,ne]

#print axioms Retirement.adjusted
#print axioms Retirement.scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
