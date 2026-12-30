import HostTypedFollowEntry

/-! The task machine actually installed by the source certificate
    recognizes a fresh worker via either socket provision or activation
    of the captured waiter. At later selections its action is exactly
    the continuous worker interpreter with checked notification. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

structure Rules (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) : Prop where
  code : Duration.layout p = true
  issue : ∀ q, Duration.Issues p q (m.dispatch q)
  first : ∀ q, Duration.Fresh p q → Pair q → m.dispatch q ≠ .fault .invalid →
    ∃ w, m.dispatch q = .next w ∧ Entered p q w ∧ Duration.InWorker w
  later : ∀ q, Duration.InWorker q →
    m.dispatch q = Signal.action p worker q (Continuous.Rounds.action p worker q)

theorem skip (away : q.ctrl.live.fid ≠ 10) :
    (Interrupt.driver p level minimum slice worker m).dispatch q =
      Signal.action p worker q (m.dispatch q) := by
  have clear : Listener.Positive.park p (Listener.Configured.time level minimum slice q) q = none := by
    cases hit : Listener.Positive.park p (Listener.Configured.time level minimum slice q) q with
    | none => rfl
    | some _ => exact (away (Interrupt.selected hit).1).elim
  simp only [Interrupt.driver,Interrupt.action,clear,Option.isSome_none,Bool.false_eq_true,if_false]

theorem birth (law : Duration.Issues p q (m.dispatch q)) :
    Duration.Issues p q ((Interrupt.driver p level minimum slice worker m).dispatch q) := by
  simp only [Interrupt.driver,Interrupt.action]
  split
  · unfold Interrupt.receive Interrupt.checked
    split <;> exact ⟨trivial,trivial⟩
  unfold Signal.action
  split
  · split <;> exact ⟨trivial,trivial⟩
  exact law

abbrev system (p : Schema.Program) (service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker caller : Raw.Budget) (o : Heap.Oracle) :=
  Interrupt.driver p level minimum slice worker
    (PoolCounter.installed p service level minimum slice worker caller o)

theorem source (code : Duration.layout p = true) (entry : Duration.clearEntry p = true) :
    Rules p worker (system p service level minimum slice worker caller o) := by
  have law := rules (service := service) (level := level) (minimum := minimum) (slice := slice)
    (worker := worker) (caller := caller) (o := o) code entry
  refine ⟨code,fun w => birth (law.birth w),?_,?_⟩
  · intro v fresh pair live
    obtain ⟨actor,empty⟩ := fresh.initial entry
    have away : v.ctrl.live.fid ≠ 10 := by rw [actor]; decide
    have same : (PoolCounter.installed p service level minimum slice worker caller o).dispatch v =
        (Duration.enable p worker
          (Duration.withWaiter p service level minimum slice worker 0 o)).dispatch v := by
      simp only [PoolCounter.installed,Offset.Alone.FirstPair.machineAt,OptionStep.route,Duration.enable,
        Duration.withWaiter,Listener.transparent empty,Listener.Configured.workerAt away,
        OptionStep.returning,Listener.Configured.untouched away]
    have none : Signal.finish p worker v = none := by
      cases hit : Signal.finish p worker v with
      | none => rfl
      | some z =>
        obtain ⟨_,_,post,_⟩ := (Signal.finished hit).1
        cases actor.symm.trans post.worker
    simp only [system,skip away,same,Duration.enable,Duration.waiterAgreement v away,
      fresh.dispatch entry] at live ⊢
    cases ok : Rounds.provision p worker v with
    | some w => exact ⟨w,rfl,provisioned pair ok,(Duration.provisionedWorker ok).1⟩
    | none =>
      cases launch : Duration.activate p worker v with
      | none => simp [ok,Duration.amend,launch,Signal.action,none] at live
      | some w =>
        have start := Duration.activated launch
        obtain ⟨_,_,capture,_⟩ := start.transfer
        exact ⟨w,by simp [Duration.amend,launch,Signal.action],
          entered pair capture.call start.replay,start.valid.1⟩
  · intro w running
    have away : w.ctrl.live.fid ≠ 10 := by rw [running.actor]; decide
    rw [system,skip away,law.later w running]

#print axioms skip
#print axioms birth
#print axioms source
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
