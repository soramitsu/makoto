import HostMixedReaderPath

/-! Main pays one call, two copies and the second call in addition
    to the actual choices of the verified readers. A shorter caller
    budget leaves no continuation check. -/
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

variable {x : Second obs}

def cost (r : Sample obs) (x : Second obs) :=
  (r.answer.choices.length+1) + (x.answer.choices.length+2) + 1

def remaining (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs)
    (r : Sample obs) (x : Second obs) : Prop :=
  cost r x < req.fuel → (listener r x).ticks < req.budget.steps →
    Runtime p req d (Dispatch.eval p r.parent req.budget req.oracle
      (req.fuel-cost r x) (listener r x) (final req r x))

theorem advance (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x)
    (d : Driver obs) :
    Reader.remaining p req d r ↔ remaining p req d r x := by
  have startEq : Raw.Nesting.resume (Reader.saved r.site r.span r.rest)
      r.answer.state.ticks = startAt r x := by
    rw [ran.tail]
    rfl
  have first : (startAt r x).ticks + 1 + 1 + x.answer.state.ticks = (returned r x).ticks := rfl
  have done : (listener r x).ticks = (returned r x).ticks + 1 := rfl
  have inside := Reader.resume (req := req) (driver := d)
    (n := req.fuel-(r.answer.choices.length+1)) (path h ok ran) h.depth beforeCopy
  have outside := Reader.resume (req := req) (driver := d)
    (n := req.fuel-(r.answer.choices.length+1)-(x.answer.choices.length+2))
    (last h ok ran) h.depth beforeListener
  unfold Reader.remaining remaining
  dsimp only
  simp only [startEq,inside,outside]
  simp only [cost,Nat.sub_sub]
  constructor
  · intro good enough time
    exact good (by omega) (by omega) (by omega) (by omega) (by omega) time
  · intro good enough _ more _ last time
    exact good (by omega) time

theorem both (source : echo bs = some p) (ready : checks p = true)
    (id : req.fid = 10) (args : req.args = []) (deep : 3 ≤ req.budget.depth) (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔
      ∀ r, Ran p req r → ∀ x, Parsed p r x → remaining p req d r x := by
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ready).1).1).1
  rw [Reader.entry source first id args deep]
  constructor
  · exact fun safe r h x ran => (advance h ready ran d).mp (safe r h)
  intro safe r h
  obtain ⟨x,ran⟩ := total source ready h
  exact (advance h ready ran d).mpr (safe r h x ran)

#print axioms advance
#print axioms both
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
