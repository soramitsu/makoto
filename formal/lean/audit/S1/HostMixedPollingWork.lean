import HostMixedShutdownPool
import HostMixedShutdownCertificate

/-! Separate the next dispatch into a retry, a fork and a
    shutdown. At a shutdown the installed machine preserves
    a valid counter across all worker-only delays. A sufficient
    read needs no further safety premise. -/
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
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
open EchoParent (onCode doneCode)
open EchoReceive (bitLive)
variable {s : Store} {total : Nat} {tail : Raw.Spine Raw.Window} {xs : List Nat}


variable {service : HostBox.Request emptyObs}

def Stage (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop) (fd : Int)
    (cap total level minimum slice : Nat) (m : Mutex.Machine) (next : Mutex.Table)
    (v w : Mutex.Start) : Prop :=
    if 0 < cap ∧ cap ≤ total then
      ∃ wait, Shutdown.Layout p f body wait ∧ Shutdown.Ready p f body wait w fd cap total ∧
        Delay.Clean m next ∧ Shutdown.Waits p f body wait fd cap total level minimum slice m next w
    else if answer v fd < 0 then
      Ready p f body l fd cap total w ∧ Offset.Alone.Safe m (.running next)
    else
      let count := EchoCounter.increment total
      WaitingFork p f body l fd cap count w (answer v fd) ∧
        ∃ child a d, Restores p f body l fd cap count m w child ∧
          PendingCharge p f body l fd cap count m w a d ∧
          PoolCounter.Duties p f body l fd cap count m w child a d next

def Work (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop) (fd : Int)
    (cap total level minimum slice : Nat) (m : Mutex.Machine) (t : Mutex.Table)
    (v : Mutex.Start) : Prop :=
  ∃ w, m.dispatch v = .next w ∧
    let next := t.resume 1 10 w
    PoolCounter.Valid next ∧
    Stage p f body l fd cap total level minimum slice m next v w

theorem Ready.work (h : Ready p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (prod : production p = true) (close : closing p = true)
    (finish : Shutdown.Source.check p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (live : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (valid : PoolCounter.Valid t) (service : HostBox.Request emptyObs)
    (level minimum : Nat) (b : Raw.Budget) (o : Heap.Oracle) :
    let m := PoolCounter.installed p service level minimum slice worker b o
    Offset.Alone.Safe m (.running t) ↔ Work p f body l fd cap total level minimum slice m t v := by
  intro m
  let base := Clock.renew p service minimum slice worker
  obtain ⟨w,step,after⟩ := h.choose layout loop src ops prod close finish space wide level minimum
    base b o
  let next := t.resume 1 10 w
  have ok : PoolCounter.Valid next := valid.same rfl
  have parent : next.tasks.read 1 = some (.live 10 w) := by
    simp [next,Tasks.Pool.resume,Tasks.Table.put]
  have chosen : Work p f body l fd cap total level minimum slice m t v ↔
      Stage p f body l fd cap total level minimum slice m next v w := by
    refine ⟨?_,fun duties => ⟨w,step,ok,duties⟩⟩
    rintro ⟨u,ran,_,duties⟩
    cases step.symm.trans ran
    exact duties
  refine Iff.trans ?_ chosen.symm
  have pureStep := FirstPair.consume live bound step
  have outcome := after.2
  unfold Stage
  by_cases stop : 0 < cap ∧ cap ≤ total
  · rw [if_pos stop] at outcome ⊢
    obtain ⟨elapsed,wait,exit,ready⟩ := outcome
    have late : 38 ≤ w.ctrl.ticks := by have := h.late; omega
    refine pureStep.trans ⟨fun safe => ⟨wait,exit,ready,?_⟩,?_⟩
    · exact (ready.pool exit late parent bound (by omega : 4 ≤ slice) ok service
        level minimum worker b o).mp safe
    · rintro ⟨_,source,run,duties⟩
      exact (run.pool source late parent bound (by omega : 4 ≤ slice) ok service
        level minimum worker b o).mpr duties
  rw [if_neg stop] at outcome ⊢
  by_cases failed : answer v fd < 0
  · rw [if_pos failed] at outcome ⊢
    exact pureStep.trans ⟨fun safe => ⟨outcome.2,safe⟩,And.right⟩
  rw [if_neg failed] at outcome ⊢
  obtain ⟨_,fork,child,restores⟩ := outcome
  refine pureStep.trans ⟨?_,?_⟩
  · intro safe
    obtain ⟨a,d,pending,eq⟩ := restores.scheduled parent bound
    exact ⟨fork,child,a,d,restores,pending,
      (PoolCounter.reduce ok parent bound pending).mp (eq.mp safe)⟩
  · rintro ⟨_,child,a,d,restored,pending,duties⟩
    obtain ⟨a',_,other,eq⟩ := restored.scheduled parent bound
    cases other.refused.symm.trans pending.refused
    exact eq.mpr ((PoolCounter.reduce ok parent bound pending).mpr duties)

#print axioms Ready.work
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
