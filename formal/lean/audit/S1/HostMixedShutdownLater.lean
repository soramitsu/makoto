import HostMixedShutdownReduced

/-! Push the reduction across every finite error prefix while
    retaining the same pair of return states and the same table. -/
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


def Later (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (t : Mutex.Table) (a : Mutex.Start) : Prop :=
  ∀ n s v, Response.Retry p level minimum slice t a n s v →
    ∀ w, Response.attempt p level minimum slice v = some (false,w,answer v fd) →
      Arrived p f body l fd cap w (answer v fd) →
        let u := offeredAt w body l
        let r := s.resume 1 10 w
        ∃ out, Trace p level minimum slice worker r w u (answer v fd) out ∧
          Continued p f body l fd cap r w u out ∧ out.pending p f body l fd cap m r u

theorem laterTurns (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : supports p = true) (close : closing p = true)
    (finish : Shutdown.Source.check p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (root : Stable p f body l fd cap level minimum slice a)
    (prepared : LateSlots.Prepared p f body l fd cap level minimum slice a)
    (init : AloneAt t a) (late : 38 ≤ a.ctrl.ticks)
    (add : base.wrap 3 = AtomicWords.add) (b : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base b o
    Returns p f body l fd cap level minimum slice worker m t a ↔
    Later p f body l fd cap level minimum slice worker m t a := by
  intro m
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun chain => forall_congr' fun _ => forall_congr' fun hit =>
      forall_congr' fun arrived => exists_congr fun _ => and_congr_right fun trace =>
        and_congr_right fun kept => trace.reduce kept arrived layout loop src ops ok close finish
          space wide root prepared init late chain hit add b o

#print axioms laterTurns
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
