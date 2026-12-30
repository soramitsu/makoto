import HostMixedPollingControlEntry
import HostMixedShallowRoutes

/-! On the two-frame path the caller loses one unit of room.
    The reader data still supplies the loop inputs and free
    destinations. Reconstruct the actual two-frame launch. -/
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
variable {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {y : Trial emptyObs} {j : Constructor.Request}

open Shallow (tall startNode)

theorem atTwo (h : Context p (tall req) r x q addr cap) (ok : ready p = true)
    (checks : check p = true) (extra : suffix p = true)
    (calls : supports p = true) (close : closing p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (add : base.wrap 3 = AtomicWords.add)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (wide : 19 ≤ slice) :
    let v := startNode req r x q addr y
    let m := OptionStep.returning p level minimum slice worker base
    Response.required p req service level minimum slice worker m v j (code r x q) cap ↔
      remaining p r.parent req service level minimum slice worker base v j
        (code r x q) (descriptor x addr) cap := by
  intro v m
  rw [Shallow.same two] at mk
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨mark,src⟩ := script source loop checks
  obtain ⟨hi,lo,ops⟩ := tailOf source loop extra
  obtain ⟨high,live,_⟩ := Capacity.start h source listener filled mk
  let a := parentAt v j (code r x q)
  have frame : Frame p r.parent a :=
    ⟨⟨high.caller.fn,high.caller.active,high.caller.views⟩,high.saved,high.back,high.held⟩
  change Local p r.parent (store a) (descriptor x addr) cap at live
  have blank : Blank (store a) := blankStart h source filled mk (supports.size calls source)
  have site : a.ctrl = OptionStep.frame (code r x q) 17 a.ctrl.ticks := rfl
  obtain ⟨valid,stable⟩ := atControl (level := level) (minimum := minimum)
    frame live blank site source loop src ops wide
  have enough : 14 ≤ slice := by omega
  have one : Only (launch v j (code r x q)) a := alone _
  unfold Response.required remaining
  rw [loop]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  by_cases off : cap = 0
  · subst cap
    simp only [if_true] at stable valid ⊢
    exact (launches valid loop src ops enough).trans
      (byReturn source loop src ops calls close space enough stable
        ⟨one,Nat.lt_succ_self 1,rfl⟩ add)
  simp only [if_neg off] at stable valid ⊢
  exact (launches valid loop src ops enough).trans
    (byReturn source loop src ops calls close space enough stable
      ⟨one.resume _,Nat.lt_succ_self 1,rfl⟩ add)

#print axioms atTwo
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
