import HostMixedShutdownSolo
import HostMixedShutdownAdvance

/-! When all admitted connections are accounted for and the
    only live thread is the parent, closing and returning is safe
    for every schedule. The first refusal at limit one is such a
    state, with the real counter update and the saved error. -/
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


theorem Ready.alone (h : Ready p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (finish : Shutdown.Source.check p = true)
    (met : 0 < cap ∧ cap ≤ total) (only : Only t v) (fresh : 1 < t.tasks.next)
    {x : Int} (cell : t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (enough : x ≥ (total : Int))
    (add : base.wrap 3 = AtomicWords.add) (wide : 11 ≤ slice)
    (level minimum : Nat) (worker caller : Raw.Budget) (o : Heap.Oracle) :
    Offset.Alone.Safe (FirstPair.machineAt p level minimum slice worker base caller o)
      (.running t) := by
  obtain ⟨wait,exit,source,copy⟩ := Shutdown.Source.verified finish layout.fn layout.program
  obtain ⟨w,step,ready,_,elapsed⟩ := h.dispatchStop layout loop src ops exit source copy
    met wide level minimum worker base caller o
  have late := h.late
  exact (FirstPair.consume only.1 fresh step).mpr
    (ready.solo exit (by omega) (only.resume w) cell range enough add (by omega : 4 ≤ slice)
      level minimum worker caller o)

variable {out : Outcome}

theorem Continued.refusedOne (kept : Continued p f body l fd 1 t w u out)
    (h : Ready p f body l fd 1 1 out.back) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (finish : Shutdown.Source.check p = true)
    (fresh : 1 < t.tasks.next) (add : base.wrap 3 = AtomicWords.add) (wide : 11 ≤ slice)
    (level minimum : Nat) (worker caller : Raw.Budget) (o : Heap.Oracle) :
    Offset.Alone.Safe (FirstPair.machineAt p level minimum slice worker base caller o)
      (.running (out.denial t u)) := by
  have bound : 1 < (out.denial t u).tasks.next := by rw [kept.effects.fresh]; exact fresh
  exact h.alone layout loop src ops finish (by decide) kept.effects.alone bound
    kept.effects.count (by decide) (by decide) add wide level minimum worker caller o

#print axioms Ready.alone
#print axioms Continued.refusedOne
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
