import HostMixedReaderCopies

/-! The port copy advances PC 1 to 2. The next call suspends main at
    PC 3. After the real connection_limit return, the final copy
    reaches PC 4. Both copies are charged, even on the shortest run. -/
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

def body (r : Sample obs) (x : Second obs) : Raw.Block :=
  ⟨launch,r.site,r.span⟩ :: x.header.block

def ctrl (r : Sample obs) (x : Second obs) (pc ticks : Nat) : Raw.Config Raw.Window :=
  ⟨⟨10,[.block ⟨body r x,pc⟩],false,false⟩,[],ticks⟩

def ticks (r : Sample obs) := 1 + r.answer.state.ticks

def startAt (r : Sample obs) (x : Second obs) := ctrl r x 1 (ticks r)
def saved (r : Sample obs) (x : Second obs) := ctrl r x 3 (ticks r+1+1)
def returned (r : Sample obs) (x : Second obs) :=
  Raw.Nesting.resume (saved r x) x.answer.state.ticks
def listener (r : Sample obs) (x : Second obs) := ctrl r x 4 ((returned r x).ticks+1)

def clock (r : Sample obs) (x : Second obs) := Raw.Nesting.budget (saved r x) (budget r x)
def lastClock (r : Sample obs) (x : Second obs) : Raw.Budget :=
  ⟨(returned r x).ticks + 1,r.budget.depth+1⟩

theorem firstStep (p : Schema.Program) (r : Sample obs) (x : Second obs) :
    Raw.step Raw.machine p (clock r x) {} (startAt r x) =
      ⟨.next,.running,ctrl r x 2 (ticks r+1)⟩ := by
  have free : ¬ (ticks r+1 > (clock r x).steps) := by
    change ¬ (ticks r+1 > ticks r+1+1 + x.steps)
    omega
  have fetch : Raw.machine.fetch ⟨body r x,1⟩ =
      some (⟨copyPort,x.header.left,x.header.leftSpan⟩,⟨body r x,2⟩) := rfl
  simp only [Raw.step,startAt,ctrl,Raw.dispatch,fetch,Raw.fetch,copyPort,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free]
  rfl

theorem secondStep (h : Ran p req r) (ran : Parsed p r x) :
    Raw.step Raw.machine p (clock r x) {} (ctrl r x 2 (ticks r+1)) =
      ⟨.call,.running,Raw.Nesting.lift false (saved r x)
        ⟨Raw.start Raw.machine 9 x.code,[],0⟩⟩ := by
  have free : ¬ (ticks r+1+1 > (clock r x).steps) := by
    change ¬ (ticks r+1+1 > ticks r+1+1+x.steps)
    omega
  have deep : ¬ (0+1 ≥ (clock r x).depth) := by
    change ¬ (0+1 ≥ r.budget.depth+1)
    have depth := h.deep
    omega
  have fetch : Raw.machine.fetch ⟨body r x,2⟩ =
      some (⟨invoke,x.header.call,x.header.callSpan⟩,⟨body r x,3⟩) := rfl
  simp only [Raw.step,ctrl,Raw.dispatch,fetch,Raw.fetch,invoke,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free,Raw.plan,Raw.invoke,ran.fn,
    ran.body,Raw.act,List.length_nil,deep]
  rfl

theorem lastStep (p : Schema.Program) (r : Sample obs) (x : Second obs) :
    Raw.step Raw.machine p (lastClock r x) {} (returned r x) =
      ⟨.next,.running,listener r x⟩ := by
  have free : ¬ ((returned r x).ticks+1 > (lastClock r x).steps) := Nat.lt_irrefl _
  have fetch : Raw.machine.fetch ⟨body r x,3⟩ =
      some (⟨copyLimit,x.header.right,x.header.rightSpan⟩,⟨body r x,4⟩) := rfl
  change Raw.step Raw.machine p (lastClock r x) {} (ctrl r x 3 (returned r x).ticks) = _
  simp only [Raw.step,ctrl,Raw.dispatch,fetch,Raw.fetch,copyLimit,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,free]
  rfl

theorem beforeCopy (late : u.steps ≤ (returned r x).ticks) :
    spent Raw.machine u (returned r x) = true := by
  change (true && decide (u.steps ≤ (returned r x).ticks)) = true
  simp [late]

theorem beforeListener (late : u.steps ≤ (listener r x).ticks) :
    spent Raw.machine u (listener r x) = true := by
  change (true && decide (u.steps ≤ (listener r x).ticks)) = true
  simp [late]

#print axioms firstStep
#print axioms secondStep
#print axioms lastStep
#print axioms beforeCopy
#print axioms beforeListener
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
