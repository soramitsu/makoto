import HostMixedShutdownRefused
import HostMixedPollingReturns

/-! The first refusal needs no residual safety premise when
    the limit is one. In all other cases keep the duties at
    the parent state after its next local dispatch. -/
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


variable {out : Outcome}

def Outcome.pending (out : Outcome) (p : Schema.Program) (f : Func) (body : Raw.Block)
    (l : Raw.Loop) (fd : Int) (cap : Nat) (m : Mutex.Machine) (t : Mutex.Table) (u : Mutex.Start) :=
  (cap ≠ 1 → Following p f body l fd cap 1 m (out.denial t u) out.back) ∧
    Following p f body l fd cap 1 m (out.grant t u) out.yes

theorem Trace.reduce (trace : Trace p level minimum slice worker (s₀.resume 1 10 w) w u
      (answer v fd) out)
    (continued : Continued p f body l fd cap (s₀.resume 1 10 w) w u out)
    (arrived : Arrived p f body l fd cap w (answer v fd))
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : supports p = true) (close : closing p = true)
    (finish : Shutdown.Source.check p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (root : Stable p f body l fd cap level minimum slice a)
    (prepared : LateSlots.Prepared p f body l fd cap level minimum slice a)
    (init : AloneAt t a) (late : 38 ≤ a.ctrl.ticks)
    (chain : Response.Retry p level minimum slice t a n s₀ v)
    (hit : Response.attempt p level minimum slice v = some (false,w,answer v fd))
    (add : base.wrap 3 = AtomicWords.add) (b : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base b o
    let s := s₀.resume 1 10 w
    out.safe m s u ↔ out.pending p f body l fd cap m s u := by
  intro m s
  have advance := trace.advance continued arrived layout loop src ops ok close finish
    space wide root prepared init late chain hit base b o
  refine advance.trans ⟨fun both => ⟨fun _ => both.1,both.2⟩,fun rest => ⟨?_,rest.2⟩⟩
  by_cases one : cap = 1
  · subst cap
    have left := (trace.ready continued arrived loop src ops close wide root prepared late
      chain hit).1
    have fresh : 1 < s.tasks.next := (init.after chain).bound
    have bound : 1 < (out.denial s u).tasks.next := by
      rw [continued.effects.fresh]
      exact fresh
    have safe := continued.refusedOne left layout loop src ops finish fresh add
      (by omega : 11 ≤ slice) level minimum worker b o
    exact (left.follow layout loop src ops (Bool.and_eq_true_iff.mp ok).1 close finish space
      wide continued.effects.alone.1 bound level minimum base b o).mp safe
  exact rest.1 one

#print axioms Trace.reduce
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
