import HostMixedShutdownHeaders
import HostMixedPollingDuties

/-! The initial parent store supplies the declared empty slots.
    Keep the shallow guard and fuel premises on the original
    request when transporting the return-state obligations. -/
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


open Shallow (tall startNode)
variable {req service input : HostBox.Request emptyObs} {r : Sample emptyObs}
    {x : Second emptyObs} {q : Plan} {addr : Int} {y : Trial emptyObs} {j : Constructor.Request}

theorem bothReaders (h : Context p input r x q addr cap) (ok : ready p = true)
    (lower : Minimum.checked p = true) (checks : check p = true) (extra : suffix p = true)
    (calls : supports p = true) (close : closing p = true) (finish : Shutdown.Source.check p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (add : base.wrap 3 = AtomicWords.add)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p input.budget (node input r x q addr y) = some j)
    (wide : 19 ≤ slice)
    (ctrl : v.ctrl = position r x q y)
    (active : v.data.host.calls.live = (node input r x q addr y).data.host.calls.live)
    (stack : v.data.host.calls.saved = (node input r x q addr y).data.host.calls.saved) :
    remaining p r.parent req service level minimum slice worker base v j (code r x q)
      (descriptor x addr) cap ↔ subsequent p r.parent req service level minimum slice worker
        base v j (code r x q) (descriptor x addr) cap := by
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨mark,src⟩ := script source loop checks
  obtain ⟨hi,lo,ops⟩ := tailOf source loop extra
  obtain ⟨high,live,_⟩ := Capacity.start h source listener filled mk
  let a := parentAt v j (code r x q)
  have frame : Frame p r.parent a := by
    refine ⟨⟨high.caller.fn,?_,?_⟩,?_,?_,rfl⟩
    · change v.data.host.calls.live.fid = 10
      rw [active]
      exact high.caller.active
    · change v.data.host.calls.live.views = []
      rw [active]
      exact high.caller.views
    · change v.data.host.calls.saved = []
      rw [stack]
      exact high.saved
    · change v.data.host.calls.live.back = []
      rw [active]
      exact high.back
  have same : store a = store (parentAt (node input r x q addr y) j (code r x q)) := rfl
  have time : 28 ≤ v.ctrl.ticks := by rw [ctrl]; exact Minimum.bound h lower filled
  refine progress source loop src ops calls close finish space add wide frame ?_ ?_ ?_ time
  · rw [same]; exact live
  · rw [same]; exact blankStart h source filled mk (supports.size calls source)
  · unfold LateSlots
    rw [same]
    exact LateSlots.fromParent h source filled mk

#print axioms bothReaders
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
