import HostMixedShallowEntry

/-! If a depth-two trace gets past both readers and takes the
    negative descriptor arm, it discharges the ordinary exit. -/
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

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

theorem diagnostic (h : Context p (tall req) r x q addr cap)
    (paid : (nested r x q true 2).ticks < req.budget.steps) (n : Nat) :
    ∃ answer, Dispatch.eval p r.parent req.budget req.oracle (n+1)
        (nested r x q true 2) (lower (memory (tall req) r x addr)) = .ordinary (.success answer) ∧
      answer.value = number 1 .U8 ∧ answer.memory = lower (memory (tall req) r x addr) := by
  let c := nested r x q true 2
  let s := updated r x (tested r x addr)
  have returned := (EchoParent.failStep h.caller rfl h.print h.newline
    (tested r x addr) (Host.charge .listen x.answer.memory.world)
    (Machine.tail x.answer.memory.tape)).2.2.2
  have call := hostStep (stack := c.live.stack) (f := r.parent) (s := s)
    (d := {data := s,result := some (number 1 .U8)}) h.plain returned
    req.oracle req.next (HostBox.start (tall req) r.parent r.frame).stock
  let t := memory (tall req) r x addr
  have openStack : room t ≠ 0 := by
    change (receive r x).room ≠ 0
    rw [restored h.first h.second]
    have deep := h.first.deep
    omega
  have high : effectAt Raw.machine (engine obs req.oracle) p r.parent t
      (nested r x q true 2).live.stack =
      .ok {data := t,result := some (number 1 .U8)} := call
  have seen : effectAt Raw.machine (engine obs req.oracle) p r.parent
      (lower (memory (tall req) r x addr)) (nested r x q true 2).live.stack =
      .ok {data := lower (memory (tall req) r x addr),result := some (number 1 .U8)} := by
    rw [effect h.plain,increase openStack,high]
    simp [mixed,project,openStack,reduceChange,t]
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
  have typed : (engine obs req.oracle).shape p r.parent (lower (memory (tall req) r x addr)) = true :=
    h.shaped h.typed.2.2
  have done : (engine obs req.oracle).finish p r.parent (lower (memory (tall req) r x addr)) (number 1 .U8) = true :=
    finish h
  rw [Dispatch.eval]
  simp only [spentEq,Bool.false_eq_true,ite_false,seen,typed,ite_true,status,done]
  exact ⟨_,rfl,rfl,rfl⟩

theorem exit (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (two : req.budget.depth = 2)
    (h : Context p (tall req) r x q addr cap) (no : descriptor x addr < 0)
    (d : Driver obs) : Runtime p req d (Dispatch.read bs req) := by
  have full := joined h id rfl (failedPath (req := tall req) h no)
  apply (entry source ok id args two h.first full lateExit d).mpr
  intro enough time _
  cases cost : req.fuel-(Limit.cost r x+6) with
  | zero => rfl
  | succ k =>
    obtain ⟨answer,done,_⟩ := diagnostic h time k
    rw [done]
    trivial

#print axioms diagnostic
#print axioms exit
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
