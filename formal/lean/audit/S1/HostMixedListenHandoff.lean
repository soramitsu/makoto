import HostMixedListenMutex

/-! The ordinary machine refuses the bodyless mutex operation.
    Its exact location passes to the scheduler only when both the
    caller's clock and the remaining evaluator fuel admit the call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

theorem stopped (h : Context p req r x q addr cap) (ok : verified p = true) (y : Trial obs) :
    effectAt Raw.machine (engine obs req.oracle) p r.parent (reached req r x addr y)
      (position r x q y).live.stack = .error .invalid := by
  obtain ⟨_,g,slot,test⟩ := selected h ok
  simp only [target,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨_,body⟩,op⟩,plain⟩,_⟩,_⟩,_⟩,_⟩ := test
  have localCall : Calls.perform p (restoredState r x addr y) mutex = .error .invalid := by
    have noOutput : Calls.output g (some 8) [.Value (.Move 7)] [] = none := by
      simp [Calls.output]
    have noRead : Calls.readTarget g (some 8) [.Value (.Move 7)] [] = false := by
      simp [Calls.readTarget]
    simp only [Calls.perform,restoredState,mutex,h.first.shape.caller,must,bind,Except.bind]
    change Calls.reach p (restoredState r x addr y) (some 8) 24 [.Value (.Move 7)] [] = _
    simp only [Calls.reach,slot,must,bind,Except.bind,op,noOutput,noRead,
      Bool.false_eq_true,if_false,Calls.call,Calls.signature,body]
    rfl
  have clear := unmarked h.plain mutex
  let a := reached req r x addr y
  have err : Calls.perform p a.host.calls mutex = .error .invalid := localCall
  change HostReserve.perform req.oracle p a mutex = _
  simp only [HostReserve.perform,clear.1,HostBox.perform,clear.2,Machine.perform,plain,
    Bool.false_eq_true,if_false,err]
  rfl

theorem handoff (h : Context p req r x q addr cap) (ok : verified p = true)
    (ran : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps) (n : Nat) :
    Dispatch.eval p r.parent req.budget req.oracle (n+1) (position r x q y)
      (reached req r x addr y) = .handoff (node req r x q addr y) := by
  obtain ⟨request,got,_⟩ := made h ok ran time
  have free : spent Raw.machine req.budget (position r x q y) = false := by
    change (true && decide (req.budget.steps ≤ (position r x q y).ticks)) = false
    simp [Nat.not_le.mpr time]
  have boundary : Entry.boundary p req.budget (position r x q y) (reached req r x addr y) =
      some (node req r x q addr y) := by
    change (do let _ ← make p req.budget (node req r x q addr y)
               return node req r x q addr y) = _
    rw [got]
    rfl
  simp only [Dispatch.eval,free,Bool.false_eq_true,if_false,stopped h ok,boundary,
    Dispatch.choose]

theorem positive (h : Context p req r x q addr cap) (ok : verified p = true)
    (yes : 0 ≤ descriptor x addr) (ran : Filled p r x y) (n : Nat) (d : Driver obs) :
    Runtime p req d (Dispatch.eval p r.parent req.budget req.oracle n
      (listener r x) (final req r x)) ↔
    (cost y < n → (position r x q y).ticks < req.budget.steps →
      Runtime p req d (.handoff (node req r x q addr y))) := by
  have path := arrived h (selected h ok).1 yes ran
  rw [Reader.resume path h.first.depth late]
  apply forall_congr'
  intro fuel
  apply forall_congr'
  intro time
  cases count : n - cost y with
  | zero => omega
  | succ k => rw [handoff h ok ran time]

#print axioms stopped
#print axioms handoff
#print axioms positive
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
