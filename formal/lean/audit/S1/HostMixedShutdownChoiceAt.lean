import HostMixedShutdownDispatch
import HostMixedShutdownDecode

/-! The next parent turn is local in every case. Moving it
    ahead of a worker preserves safety without requiring the
    scheduler to pick the parent first. -/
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


def After (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v w : Mutex.Start) : Prop :=
  w.aux = v.aux ∧
    if 0 < cap ∧ cap ≤ total then
      w.ctrl.ticks = v.ctrl.ticks+11 ∧
        ∃ z, Shutdown.Layout p f body z ∧ Shutdown.Ready p f body z w fd cap total
    else if answer v fd < 0 then
      w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ Ready p f body l fd cap total w
    else
      w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧
        WaitingFork p f body l fd cap (EchoCounter.increment total) w (answer v fd) ∧
        ∃ child, Restores p f body l fd cap (EchoCounter.increment total) m w child

theorem Ready.choose (h : Ready p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (prod : production p = true) (close : closing p = true)
    (finish : Shutdown.Source.check p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (level minimum : Nat)
    (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ w, m.dispatch v = .next w ∧ After p f body l fd cap total m v w := by
  intro m
  by_cases met : 0 < cap ∧ cap ≤ total
  · obtain ⟨wait,exit,source,copy⟩ := Shutdown.Source.verified finish layout.fn layout.program
    obtain ⟨w,step,ready,aux,time⟩ := h.dispatchStop layout loop src ops exit source copy met
      (by omega : 11 ≤ slice) level minimum worker base caller o
    exact ⟨w,step,aux,by rw [if_pos met]; exact ⟨time,wait,exit,ready⟩⟩
  obtain ⟨w,step,aux,result⟩ := h.round layout loop src ops prod close (by omega) space wide
    level minimum base caller o
  exact ⟨w,step,aux,by rw [if_neg met]; exact result⟩

def Following (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (t : Mutex.Table) (v : Mutex.Start) :=
  ∃ w, m.dispatch v = .next w ∧ After p f body l fd cap total m v w ∧
    Offset.Alone.Safe m (.running (t.resume 1 10 w))

theorem Ready.follow (h : Ready p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (prod : production p = true) (close : closing p = true)
    (finish : Shutdown.Source.check p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (live : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    Offset.Alone.Safe m (.running t) ↔ Following p f body l fd cap total m t v := by
  intro m
  obtain ⟨w,step,out⟩ := h.choose layout loop src ops prod close finish space wide level minimum
    base caller o
  exact ⟨fun safe => ⟨w,step,out,(FirstPair.consume live bound step).mp safe⟩,
    fun ⟨_,turn,_,safe⟩ => (FirstPair.consume live bound turn).mpr safe⟩

#print axioms Ready.choose
#print axioms Ready.follow
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
