import HostMixedPollingCharged

/-! Apply the scheduling result to the installed service. A retry
    retains the previous count. A successful accept increments before
    scheduling the fork. The workers may run again before a refusal
    updates the counter. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

variable {fd : Int} {cap total : Nat} {body : Raw.Block} {l : Raw.Loop}
    {d : Again.Increment} {k : Option Tasks.TaskId → Mutex.Start}

variable {worker : Raw.Budget} {slice : Nat} {z : SetupSpans}
    {mark : Spans} {hi lo : Schema.Span}

def ForkDuties (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v child a : Mutex.Start)
    (t : Mutex.Table) :=
  Delay.Clean m t ∧ ∀ s, Delay m t (.running s) →
    Offset.Alone.Safe m (.running (FirstPair.declined s (offeredAt v body l) child a)) ∧
    Granted p f body l fd cap total m v child s

theorem PendingCharge.duties (pending : PendingCharge p f body l fd cap total m v a d)
    (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (add : m.wrap 3 = AtomicWords.add)
    (cells : ∀ s, Delay m t (.running s) →
      ∀ r, Delay m (FirstPair.declined s (offeredAt v body l) child a) (.running r) →
      ∃ y, CounterAt r y) :
    ForkDuties p f body l fd cap total m v child a t ↔ Delay.Clean m t ∧
      ∀ s, Delay m t (.running s) →
        let no := FirstPair.declined s (offeredAt v body l) child a
        (Delay.Clean m no ∧ ∀ r, Delay m no (.running r) → ∀ y, CounterAt r y →
          Charged p f body l fd cap total m v d r y) ∧
        Granted p f body l fd cap total m v child s := by
  unfold ForkDuties
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun path => ?_
  have fresh := (path.live parent bound).2
  exact and_congr (pending.scheduled rfl fresh add (cells s path)) Iff.rfl

theorem Ready.scheduled (h : Ready p f body l fd cap total v)
    (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : production p = true) (closeOK : closing p = true)
    (openCap : cap = 0 ∨ total < cap)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 14 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ w, m.dispatch v = .next w ∧ w.aux = v.aux ∧
      if answer v fd < 0 then
        w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ Ready p f body l fd cap total w ∧
        (Offset.Alone.Safe m (.running t) ↔ Offset.Alone.Safe m (.running (t.resume 1 10 w)))
      else
        let count := EchoCounter.increment total
        w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧
        WaitingFork p f body l fd cap count w (answer v fd) ∧
        ∃ child a d, Restores p f body l fd cap count m w child ∧
          PendingCharge p f body l fd cap count m w a d ∧
          (Offset.Alone.Safe m (.running t) ↔
            ForkDuties p f body l fd cap count m w child a (t.resume 1 10 w)) := by
  intro m
  obtain ⟨w,step,held,after⟩ := h.round layout loop src ops ok closeOK openCap space wide
    level minimum base caller o
  have pureStep := FirstPair.consume parent bound step
  refine ⟨w,step,held,?_⟩
  by_cases failed : answer v fd < 0
  · rw [if_pos failed] at after ⊢
    exact ⟨after.1,after.2,pureStep⟩
  rw [if_neg failed] at after ⊢
  obtain ⟨time,waiting,child,launch⟩ := after
  have main : (t.resume 1 10 w).tasks.read 1 = some (.live 10 w) := rfl
  obtain ⟨a,d,pending,iff⟩ := launch.scheduled main bound
  exact ⟨time,waiting,child,a,d,launch,pending,pureStep.trans iff⟩

#print axioms PendingCharge.duties
#print axioms Ready.scheduled
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
