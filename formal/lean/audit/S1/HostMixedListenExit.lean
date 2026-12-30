import HostMixedListenFailure

/-! At the original caller clocks, insufficient fuel or ticks may cut
    the failed listener path. When the last statement is funded, the
    parent returns the U8 diagnostic status one. -/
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

theorem lateExit (low : u.steps ≤ (nested r x q true 2).ticks) :
    spent Raw.machine u (nested r x q true 2) = true := by
  change (true && decide (u.steps ≤ (nested r x q true 2).ticks)) = true
  simp [low]

theorem actualExit (h : Context p req r x q addr cap)
    (paid : (nested r x q true 2).ticks < req.budget.steps) (n : Nat) :
    ∃ answer, Dispatch.eval p r.parent req.budget req.oracle (n+1)
        (nested r x q true 2) (memory req r x addr) = .ordinary (.success answer) ∧
      answer.value = number 1 .U8 ∧ answer.memory = memory req r x addr := by
  let c := nested r x q true 2
  let s := updated r x (tested r x addr)
  have returned := (EchoParent.failStep h.caller rfl h.print h.newline
    (tested r x addr) (Host.charge .listen x.answer.memory.world)
    (Machine.tail x.answer.memory.tape)).2.2.2
  have call := hostStep (stack := c.live.stack) (f := r.parent) (s := s)
    (d := {data := s,result := some (number 1 .U8)}) h.plain returned
    req.oracle req.next (HostBox.start req r.parent r.frame).stock
  have seen : effectAt Raw.machine (engine obs req.oracle) p r.parent
      (memory req r x addr) (nested r x q true 2).live.stack =
      .ok {data := memory req r x addr,result := some (number 1 .U8)} := call
  have spentEq : spent Raw.machine req.budget (nested r x q true 2) = false := by
    change (true && decide (req.budget.steps ≤ (nested r x q true 2).ticks)) = false
    simp [Nat.not_le.mpr paid]
  have status : (Raw.step Raw.machine p req.budget {} (nested r x q true 2)).status =
      .returned := by
    have free : ¬ (elapsed r x+4+2+1 > req.budget.steps) := Nat.not_lt.mpr paid
    have fetch : Raw.machine.fetch ⟨EchoParent.failure q.failed,2⟩ =
        some (⟨.Return (some (.Const (.Int "1" .U8))),10,q.failed.exit⟩,
          ⟨EchoParent.failure q.failed,3⟩) := rfl
    simp only [Raw.step,nested,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true,free]
    rfl
  have typed : (engine obs req.oracle).shape p r.parent (memory req r x addr) = true :=
    h.shaped h.typed.2.2
  rw [Dispatch.eval]
  simp only [spentEq,Bool.false_eq_true,ite_false,seen,typed,ite_true,status,finish h]
  exact ⟨_,rfl,rfl,rfl⟩

theorem exit (h : Context p req r x q addr cap) (no : descriptor x addr < 0)
    (d : Driver obs) (n : Nat) :
    Runtime p req d (Dispatch.eval p r.parent req.budget req.oracle n
      (listener r x) (final req r x)) := by
  apply (Reader.resume (failedPath h no) h.first.depth lateExit).mpr
  intro fuel paid
  cases eq : n-6 with
  | zero => rfl
  | succ k =>
    obtain ⟨answer,done,_⟩ := actualExit h paid k
    rw [done]
    trivial

#print axioms lateExit
#print axioms actualExit
#print axioms exit
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
