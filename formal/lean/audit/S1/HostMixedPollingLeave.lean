import HostMixedPollingFinished

/-! The true comparison leaves the loop at the original Break.
    The PC 65 close is next and no host choice has been consumed. -/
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

namespace Count

theorem leave (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark)
    (met : 0 < cap ∧ cap ≤ total) (paid : n+6 ≤ b.steps) :
    Listener.Positive.steps b p f [33,34,35,36,0,38,39]
      (Mutex.movedTo a (cursor l.body 0 (spine body l) n) s) =
        some (Mutex.movedTo a (cursor body 22 [] (n+6)) (done s cap)) := by
  obtain ⟨_,valid,flag⟩ := finished live src
  obtain ⟨_,read⟩ := src.skip
  rw [bounded base live src met (by omega : n+4 ≤ b.steps)]
  rw [branch base valid read flag (by omega : n+4 < b.steps)]
  have fetch : (doneCode mark)[0]? = some ⟨.Break 0,39,mark.done⟩ := rfl
  refine Capacity.ordinary (xs := []) (mark := .brk) (ad := {})
    (s := done s cap) (c' := cursor body 22 [] (n+6))
    (tail := .block ⟨l.body,3⟩ :: spine body l) (n := n+5)
    base valid.toLocal fetch (by omega) rfl rfl rfl (EchoParent.skip base.caller false) ?_
  simp only [Raw.step,cursor,Raw.dispatch,Raw.machine,Raw.advance,
    Raw.fetch,Raw.locking,ite_false,
    show ¬n+5+1 > b.steps by omega]
  rfl

#print axioms leave
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
