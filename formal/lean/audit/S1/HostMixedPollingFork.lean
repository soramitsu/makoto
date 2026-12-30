import HostMixedPollingTrace

/-! At a reached launch every guard follows from the checked
    layout, the stable loop state and the worker budget. The
    remaining obligations start at the two real scheduler tables. -/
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

theorem Arrived.fork (arrived : Arrived p f body l fd cap w (answer v fd))
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : supports p = true) (close : closing p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (root : Stable p f body l fd cap level minimum slice a)
    (init : AloneAt t a) (add : base.wrap 3 = AtomicWords.add)
    (chain : Response.Retry p level minimum slice t a n s₀ v)
    (hit : Response.attempt p level minimum slice v = some (false,w,answer v fd)) :
    let u := offeredAt w body l
    let s := s₀.resume 1 10 w
    let m := FirstPair.machineAt p level minimum slice worker base b o
    ∃ out, Trace p level minimum slice worker s w u (answer v fd) out ∧
      Continued p f body l fd cap s w u out ∧
      (Response.branches p level minimum slice worker
        (OptionStep.returning p level minimum slice worker base) m s w ↔ out.safe m s u) := by
  intro u s m
  obtain ⟨blank,child,ran⟩ := arrived.sent layout loop src ops ok space wide root chain hit
  have ret := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  have input := (arrived.snapshot src ops).inspect close blank
  simp only [closing,layout.fn,Option.any_some,Bool.and_eq_true] at close
  have paid : Raw.Data.inRange .U64 0 = true := by decide
  have prior := init.after chain
  have solo : Only s w := prior.one.resume w
  have new : 1 < s.tasks.next := prior.bound
  obtain ⟨no,yes,d,afterNo,rejected,refuse,grant,request,rejoined,table,kept,_,live,iff⟩ :=
    FirstPair.headers (base := base) (caller := b) (o := o) (minimum := minimum)
      ran (supports.checked ok) (arrived.source layout loop ret) arrived.free (by omega : 4 ≤ slice)
      input close.2.2 solo new prior.counter paid add
      (OptionStep.returning p level minimum slice worker base)
  subst afterNo
  refine ⟨⟨child,no,yes,d,rejected⟩,⟨ran,refuse,grant,request,rejoined⟩,?_,?_⟩
  · exact ⟨arrived.refused layout loop src ops ret ran refuse input close.2.2 paid request rejoined,
      arrived.granted layout loop src ops ret ran grant,kept,live⟩
  exact (Response.splitOffer solo (Nat.ne_of_gt new) (by omega : 5 ≤ slice)).trans iff

#print axioms Arrived.fork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
