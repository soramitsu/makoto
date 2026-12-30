import HostMixedShallowGuard

/-! Compose the actual reader calls, the two copies and a listener
    suffix at a single common clock. The larger stack budget serves as
    a reference execution with one extra frame. -/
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

def tall (req : HostBox.Request obs) :=
  {req with budget := {req.budget with depth := req.budget.depth+1}}

def ample (req : HostBox.Request obs) (z : Raw.Config Raw.Window) : Raw.Budget :=
  ⟨z.ticks+1,req.budget.depth+1⟩

def beginAt (r : Sample obs) := cursor r.site r.span r.rest
def boot (req : HostBox.Request obs) (r : Sample obs) :=
  HostBox.start (tall req) r.parent r.frame

theorem retime (path : Live Raw.machine (engine obs o) p f b n c l z t)
    (after : z.ticks < u.steps) (depth : u.depth = b.depth) :
    Live Raw.machine (engine obs o) p f u n c l z t := by
  induction path with
  | here => exact .here _ _
  | @more j c z s v d go tail ih =>
    have early := Nat.lt_of_le_of_lt (Nat.le_trans (Sequence.later _) (beforeEnd tail)) after
    have time : spent Raw.machine u c = false := by
      unfold spent
      split <;> simp [Nat.not_le.mpr early]
    have eq : Raw.step Raw.machine p u d.advice c = Raw.step Raw.machine p b d.advice c := by
      rcases Nat.le_total u.steps b.steps with le|le
      · exact StepBudget.same le depth time
      · exact (StepBudget.same le depth.symm (unspent (.inl go.2.2.1))).symm
    obtain ⟨hit,shape,status,result⟩ := go
    apply Live.more (d := d) ⟨hit,shape,by rw [eq]; exact status,result⟩
    rw [eq]
    exact ih after

theorem readers (h : Context p (tall req) r x q addr cap) (id : req.fid = 10)
    (enough : (listener r x).ticks < b.steps) (depth : b.depth = req.budget.depth+1) :
    Live Raw.machine (engine obs req.oracle) p r.parent b (Limit.cost r x)
      (beginAt r) (boot req r) (listener r x) (final (tall req) r x) := by
  have test := (Bool.and_eq_true_iff.mp h.ready).1
  have outer := (layout h.first test).1
  simp only [Reader.checks,Bool.and_eq_true,h.first.shape.caller,Option.any_some] at outer
  have run := h.first
  have initial := Reader.called (req := tall req) outer.1.1 run.shape outer.2.1 id
    run.depth run.deep run.child run.run run.word r.site r.span r.rest
  have startEq : Raw.Nesting.resume (Reader.saved r.site r.span r.rest)
      r.answer.state.ticks = startAt r x := by
    rw [h.second.tail]
    rfl
  rw [startEq] at initial
  have total : b.depth = r.budget.depth+1 := depth.trans run.depth
  have mid : (returned r x).ticks < b.steps :=
    Nat.lt_trans (Nat.lt_succ_self _) enough
  have start : (startAt r x).ticks < b.steps := by
    change (startAt r x).ticks+1+1+x.answer.state.ticks < b.steps at mid
    omega
  have first := retime initial start total
  have second := retime (path run test h.second) mid total
  have last := retime (last run test h.second) enough total
  have both := concatenate (concatenate first second) last
  rw [show Limit.cost r x = 1+(x.answer.choices.length+2+(r.answer.choices.length+1)) by
    unfold Limit.cost; omega]
  exact both

theorem joined (h : Context p (tall req) r x q addr cap) (id : req.fid = 10)
    (depth : b.depth = r.budget.depth+1)
    (tail : Live Raw.machine (engine obs req.oracle) p r.parent b n
      (listener r x) (final (tall req) r x) z t) :
    Live Raw.machine (engine obs req.oracle) p r.parent (ample req z) (Limit.cost r x+n)
      (beginAt r) (boot req r) z t := by
  have enough : (listener r x).ticks < (ample req z).steps := Nat.lt_succ_of_le (beforeEnd tail)
  have first := readers h id enough rfl
  have second := retime (u := ample req z) tail (Nat.lt_succ_self _) (h.first.depth.trans depth.symm)
  rw [Nat.add_comm]
  exact concatenate first second

#print axioms retime
#print axioms readers
#print axioms joined
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
