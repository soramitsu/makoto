import HostMixedListenStore

/-! Track the control window through the host call and the following
    conditional. The success arm contains an empty block. Popping it
    consumes evaluator fuel and leaves the tick counter unchanged. -/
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

def code (r : Sample obs) (x : Second obs) (q : Plan) : Raw.Block :=
  ⟨launch,r.site,r.span⟩ :: ⟨copyPort,x.header.left,x.header.leftSpan⟩ ::
  ⟨Limit.invoke,x.header.call,x.header.callSpan⟩ ::
  ⟨copyLimit,x.header.right,x.header.rightSpan⟩ ::
  ⟨EchoParent.listenOp,x.header.next.site,x.header.next.span⟩ :: q.body

def elapsed (r : Sample obs) (x : Second obs) := (listener r x).ticks

def atMain (r : Sample obs) (x : Second obs) (q : Plan) (pc time : Nat) :
    Raw.Config Raw.Window :=
  ⟨⟨10,[.block ⟨code r x q,pc⟩],false,false⟩,[],time⟩

def atStep (r : Sample obs) (x : Second obs) (q : Plan) (i : Nat) :=
  atMain r x q (4+i) (elapsed r x+i)

def nested (r : Sample obs) (x : Second obs) (q : Plan) (fail : Bool) (i : Nat) :
    Raw.Config Raw.Window :=
  let inside := if fail then EchoParent.failure q.failed else []
  ⟨⟨10,[.block ⟨inside,i⟩,.block ⟨code r x q,8⟩],false,false⟩,[],elapsed r x+4+i⟩

def clock (r : Sample obs) (x : Second obs) : Raw.Budget :=
  ⟨elapsed r x+7,r.budget.depth+1⟩

theorem original (h : Context p req r x q addr cap) : listener r x = atStep r x q 0 := by
  have eq : Limit.body r x = code r x q := by
    have kind := (site h.first h.ready h.second).2
    simp only [Limit.body,Header.block,code,h.tail,← kind]
    cases x.header.next
    rfl
  unfold listener ctrl
  rw [eq]
  rfl

theorem listenStep (h : Context p req r x q addr cap) :
    Raw.step Raw.machine p (clock r x) {} (atStep r x q 0) =
      ⟨.next,.running,atStep r x q 1⟩ := by
  have host := h.host
  simp only [leaf,Option.any_eq_true,Option.isNone_iff_eq_none] at host
  obtain ⟨g,slot,fn⟩ := host
  have free : ¬ (elapsed r x+0+1 > (clock r x).steps) := by unfold clock;dsimp;omega
  have fetch : Raw.machine.fetch ⟨code r x q,4+0⟩ =
      some (⟨EchoParent.listenOp,x.header.next.site,x.header.next.span⟩,⟨code r x q,5⟩) := rfl
  simp only [Raw.step,atStep,atMain,Raw.dispatch,fetch,Raw.fetch,EchoParent.listenOp,
    Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,free,Raw.plan,Raw.invoke,slot,fn]
  rfl

theorem copyStep (p : Schema.Program) (r : Sample obs) (x : Second obs) (q : Plan) :
    Raw.step Raw.machine p (clock r x) {} (atStep r x q 1) =
      ⟨.next,.running,atStep r x q 2⟩ := by
  have free : ¬ (elapsed r x+1+1 > (clock r x).steps) := by unfold clock;dsimp;omega
  have fetch : Raw.machine.fetch ⟨code r x q,4+1⟩ =
      some (⟨copy,5,q.copy⟩,⟨code r x q,6⟩) := rfl
  simp only [Raw.step,atStep,atMain,Raw.dispatch,fetch,Raw.fetch,copy,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free]
  rfl

theorem testStep (p : Schema.Program) (r : Sample obs) (x : Second obs) (q : Plan) :
    Raw.step Raw.machine p (clock r x) {} (atStep r x q 2) =
      ⟨.next,.running,atStep r x q 3⟩ := by
  have free : ¬ (elapsed r x+2+1 > (clock r x).steps) := by unfold clock;dsimp;omega
  have fetch : Raw.machine.fetch ⟨code r x q,4+2⟩ =
      some (⟨compare,6,q.compare⟩,⟨code r x q,7⟩) := rfl
  simp only [Raw.step,atStep,atMain,Raw.dispatch,fetch,Raw.fetch,compare,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free]
  rfl

theorem branchStep (p : Schema.Program) (r : Sample obs) (x : Second obs) (q : Plan)
    (fail : Bool) :
    Raw.step Raw.machine p (clock r x) {condition := fail} (atStep r x q 3) =
      ⟨.enter,.running,nested r x q fail 0⟩ := by
  have free : ¬ (elapsed r x+3+1 > (clock r x).steps) := by unfold clock;dsimp;omega
  have fetch : Raw.machine.fetch ⟨code r x q,4+3⟩ =
      some (⟨branch q.failed,7,q.branch⟩,⟨code r x q,8⟩) := rfl
  simp only [Raw.step,atStep,atMain,Raw.dispatch,fetch,Raw.fetch,branch,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free]
  rfl

#print axioms original
#print axioms listenStep
#print axioms copyStep
#print axioms testStep
#print axioms branchStep
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
