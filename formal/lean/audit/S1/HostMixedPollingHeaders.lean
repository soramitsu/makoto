import HostMixedPollingReturns

/-! Reconstruct the two header states from the reader context.
    The launched task table supplies the sole live task, its
    fresh identifier and the zero failure counter. -/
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

def remaining (p : Schema.Program) (f : Func) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (base : Mutex.Machine)
    (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) (fd : Int) (cap : Nat) : Prop :=
  let m := FirstPair.machineAt p level minimum slice worker base req.budget req.oracle
  let t := launch v j body
  let a := parentAt v j body
  Both.allows req service v.ctrl.ticks 1 0 = true →
    Both.allows req service v.ctrl.ticks 6 1 = true →
      match Raw.Retry.listener body with
      | none => False
      | some l =>
        let goal := Returns p f body l fd cap level minimum slice worker m
        let u := headerAt a body l a.ctrl.ticks cap
        if cap = 0 then goal t a else goal (t.resume 1 10 u) u

theorem headers (h : Context p req r x q addr cap) (ok : ready p = true)
    (checks : check p = true) (extra : suffix p = true)
    (calls : supports p = true) (close : closing p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (add : base.wrap 3 = AtomicWords.add)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 19 ≤ slice) :
    let v := node req r x q addr y
    let m := OptionStep.returning p level minimum slice worker base
    required p r.parent req service level minimum slice worker m v j (code r x q)
      (descriptor x addr) cap ↔ remaining p r.parent req service level minimum slice worker
        base v j (code r x q) (descriptor x addr) cap := by
  intro v m
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨mark,src⟩ := script source loop checks
  obtain ⟨hi,lo,ops⟩ := tailOf source loop extra
  have stable := stableFirst (level := level) (minimum := minimum)
    h ok listener filled mk source loop src ops wide (supports.size calls source)
  have enough : 14 ≤ slice := by omega
  let t := launch v j (code r x q)
  let a := parentAt v j (code r x q)
  have one : Only t a := alone _
  unfold required remaining
  rw [loop]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  by_cases off : cap = 0
  · subst cap
    simp only [if_true] at stable ⊢
    exact byReturn source loop src ops calls close space enough stable
      ⟨one,by exact Nat.lt_succ_self 1,rfl⟩ add
  simp only [if_neg off] at stable ⊢
  exact byReturn source loop src ops calls close space enough stable
    ⟨one.resume _,by exact Nat.lt_succ_self 1,rfl⟩ add

#print axioms headers
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
