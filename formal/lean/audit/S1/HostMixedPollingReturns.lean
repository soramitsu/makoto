import HostMixedPollingFork

/-! On a fixed launch transcript, replay gives an exact criterion
    on the two successor pools. Quantification over finite retry
    prefixes includes tapes that never reach a launch. -/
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

def Returns (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (t : Mutex.Table) (a : Mutex.Start) : Prop :=
  ∀ n s v, Response.Retry p level minimum slice t a n s v →
    ∀ w, Response.attempt p level minimum slice v = some (false,w,answer v fd) →
      Arrived p f body l fd cap w (answer v fd) →
        let u := offeredAt w body l
        let r := s.resume 1 10 w
        ∃ out, Trace p level minimum slice worker r w u (answer v fd) out ∧
          Continued p f body l fd cap r w u out ∧ out.safe m r u

theorem byReturn (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : supports p = true) (close : closing p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (root : Stable p f body l fd cap level minimum slice a)
    (init : AloneAt t a) (add : base.wrap 3 = AtomicWords.add) :
    let m := FirstPair.machineAt p level minimum slice worker base b o
    Launches p f body l fd cap level minimum slice worker
      (OptionStep.returning p level minimum slice worker base) m t a ↔
    Returns p f body l fd cap level minimum slice worker m t a := by
  intro m
  refine forall_congr' fun k => forall_congr' fun s => forall_congr' fun q =>
    forall_congr' fun path => forall_congr' fun r => forall_congr' fun ran =>
    forall_congr' fun h => ?_
  obtain ⟨out,checked,kept,eq⟩ := Arrived.fork (base := base) (b := b) (o := o)
    h layout loop src ops ok close space wide root init add path ran
  refine eq.trans ⟨fun good => ⟨out,checked,kept,good⟩,?_⟩
  rintro ⟨other,read,_,safe⟩
  cases checked.unique read
  exact safe

#print axioms byReturn
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
