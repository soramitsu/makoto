import HostMixedPollingStable

/-! Establish the launch invariant at the two initial dispatch
    points, accounting for the setup inside the uncapped read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

def supports (p : Schema.Program) :=
  production p && p.fns[10]?.any fun f => decide (43 < f.locals.length)

theorem stableFirst (h : Context p req r x q addr cap) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (source : Layout p r.parent (code r x q) z) (loop : Raw.Retry.listener (code r x q) = some l)
    (src : Script p r.parent l mark) (ops : Tail r.parent l hi lo)
    (wide : 19 ≤ slice) (size : 43 < r.parent.locals.length) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let v := headerAt a (code r x q) l a.ctrl.ticks cap
    Stable p r.parent (code r x q) l (descriptor x addr) cap level minimum slice
      (if cap = 0 then a else v) := by
  intro a v
  obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
  have fresh : Blank (store v) := (blankStart h source filled mk size).header cap
  have here : InLoop p r.parent (code r x q) l (descriptor x addr) cap v :=
    ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
  split
  next off =>
    subst cap
    have paid : v.ctrl.ticks+socketCost 0 ≤ (time level minimum slice a).steps :=
      Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
    obtain ⟨_,_,_,hit,short,after⟩ := here.preserved fresh loop src ops paid
    have read := uncapped h ok listener filled mk loop short hit
    intro flag w x found
    cases Option.some.inj (found.symm.trans read)
    exact after
  exact here.stable fresh loop src ops (by omega)

#print axioms stableFirst
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
