import HostMixedListenPayload

/-! On the nonnegative listener branch main calls empty_stats at
    slot fifteen and resumes on the mutex instruction. Charge the
    actual child choices and its actual returned tick count. -/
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

def pending (r : Sample obs) (x : Second obs) (q : Plan) :=
  atMain r x q 9 (elapsed r x+4+1)

def large (r : Sample obs) (x : Second obs) (q : Plan) :=
  Raw.Nesting.budget (pending r x q) (statsBudget r)

def position (r : Sample obs) (x : Second obs) (q : Plan) (y : Trial obs) :=
  Raw.Nesting.resume (pending r x q) y.out.state.ticks

def node (req : HostBox.Request obs) (r : Sample obs) (x : Second obs) (q : Plan)
    (addr : Int) (y : Trial obs) : Node obs :=
  ⟨position r x q y,reached req r x addr y,fun _ => none⟩

def cost (y : Trial obs) := y.out.choices.length+1+5

theorem callStep (h : Context p req r x q addr cap) (made : Filled p r x y) :
    Raw.step Raw.machine p (large r x q) {} (atStep r x q 4) =
      ⟨.call,.running,Raw.Nesting.lift false (pending r x q)
        ⟨Raw.start Raw.machine 15 y.body,[],0⟩⟩ := by
  have free : ¬ (elapsed r x+4+1 > (large r x q).steps) := by
    change ¬ (elapsed r x+4+1 > elapsed r x+4+1+3)
    omega
  have deep : ¬ (0+1 ≥ (large r x q).depth) := by
    change ¬ (0+1 ≥ r.budget.depth+1)
    have depth := h.first.deep
    omega
  have fetch : Raw.machine.fetch ⟨code r x q,4+4⟩ =
      some (⟨create,11,q.stats⟩,⟨code r x q,9⟩) := rfl
  simp only [Raw.step,atStep,atMain,Raw.dispatch,fetch,Raw.fetch,create,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free,Raw.plan,Raw.invoke,made.fn,
    made.body,Raw.act,List.length_nil,deep]
  rfl

theorem arrived (h : Context p req r x q addr cap) (ok : statsChecks p = true)
    (yes : 0 ≤ descriptor x addr) (made : Filled p r x y) :
    Live Raw.machine (engine obs req.oracle) p r.parent (large r x q) (cost y)
      (listener r x) (final req r x) (position r x q y) (reached req r x addr y) := by
  have before : (atStep r x q 4).ticks < (clock r x).steps := by
    change elapsed r x+4 < elapsed r x+7
    omega
  have after : (atStep r x q 4).ticks < (large r x q).steps := by
    change elapsed r x+4 < elapsed r x+4+1+3
    omega
  have first := samePrefix (success h yes) before after rfl
  obtain ⟨call,valid,shape⟩ := openCall h ok made
  have nested := embed h.plain valid made.ran (delivery h ok made) r.parent
    (pending r x q) req.oracle req.next (HostBox.start req r.parent r.frame).stock
  refine concatenate (n := y.out.choices.length+1) first ?_
  exact more (s := updated r x (tested r x addr))
    (t := Machine.Nest.lift (waiting r x addr) (startStats r x y.child))
    h.plain call shape (callStep h made) nested

theorem late (low : u.steps ≤ (position r x q y).ticks) :
    spent Raw.machine u (position r x q y) = true := by
  change (true && decide (u.steps ≤ (position r x q y).ticks)) = true
  simp [low]

#print axioms callStep
#print axioms arrived
#print axioms late
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
