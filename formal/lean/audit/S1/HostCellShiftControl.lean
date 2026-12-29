import HostCellShiftRun

/-! Pay at 44 to open shift. Its return is followed by subtraction at
    45, assignment at 46, a loop-top charge and the length guard at
    23. A zero remainder returns to the recording lock at 47. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (shiftKind usedOps usedPath)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def before (x : Route) : Config := x.finish false
def parent (x : Route) : Config := ⟨Complete.pending x.body x.inner 16,x.saved,(before x).ticks+1⟩
def after (x : Route) (ticks : Nat) := Raw.Nesting.resume (parent x) ticks
def replies (left : Nat) : List Raw.Advice := [{},{},{},{},{},{},{},{condition := decide (0 < left)}]
def again (x : Route) (ticks left : Nat) : Config :=
  EchoStart.cursor x.saved ((after x ticks).ticks+4)
    (if 0 < left then (Complete.pending x.body x.inner 0).stack else x.body.inside 16)

variable {p : Schema.Program} {g : Func} {x : Route} {b : Raw.Budget}
    {code : Raw.Block} {ticks left : Nat}

theorem lengths (src : Source x.inner x.j x.l) : x.inner.body.length = 18 := by
  have n := congrArg List.length src
  simp only [EchoWriteback.kinds,List.length_map,List.length_drop] at n
  change x.inner.body.length - 9 = 9 at n
  omega

theorem invokeStep (src : Source x.inner x.j x.l) (slot : p.fns[6]? = some g)
    (body : g.body = some code) (room : 0 < b.depth) :
    Raw.step Raw.machine p (budget (parent x) b) {} (before x) =
      ⟨.call,.running,lift (parent x) (init code)⟩ := by
  obtain ⟨loc,site⟩ := fetched (i := 6) (site := 44) (k := shiftKind) src rfl
  change x.inner.body[15]? = _ at site
  have plan : Raw.plan p {} ⟨shiftKind,44,loc⟩ = .call 6 false false code := by
    simp [Raw.plan,shiftKind,Raw.invoke,slot,body]
  have depth : ¬x.saved.length+1 ≥ b.depth + (x.saved.length+1) := by omega
  simp only [before,parent,Route.finish,EchoStart.cursor,Complete.pending,Bool.false_eq_true,
    if_false,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,site,Option.map_some,Raw.fetch,
    Bool.and_false,budget,Raw.Nesting.budget,plan,Raw.act,depth]
  split
  · omega
  · rfl

theorem control (src : Source x.inner x.j x.l) (ticks left : Nat)
    (within : (after x ticks).ticks + 4 ≤ b.steps) :
    Raw.run Raw.machine p b (after x ticks) (replies left) =
      (.running,again x ticks left) := by
  obtain ⟨j,first⟩ := fetched (i := 7) (site := 45)
    (k := .Let 32 EchoWriteback.subtraction) src rfl
  obtain ⟨l,second⟩ := fetched (i := 8) (site := 46)
    (k := .Assign ⟨5,[]⟩ (.Copy 32)) src rfl
  change x.inner.body[16]? = _ at first
  change x.inner.body[17]? = _ at second
  have last : x.inner.body[18]? = none := List.getElem?_eq_none (by rw [lengths src]; decide)
  let n := (parent x).ticks + ticks
  change n+4 ≤ b.steps at within
  have paid1 : ¬n + 1 > b.steps := by omega
  have paid2 : ¬n + 2 > b.steps := by omega
  have paid3 : ¬n + 3 > b.steps := by omega
  have paid4 : ¬n + 4 > b.steps := by omega
  have state : after x ticks = ⟨Complete.pending x.body x.inner 16,x.saved,n⟩ := rfl
  rw [state]
  simp only [replies,Raw.run,Complete.pending,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
    first,second,last,Option.map_some,Option.map_none,Raw.fetch,Bool.and_false,Bool.false_eq_true,
    if_false,paid1,paid2,paid3,paid4,Raw.plan,Raw.atom,Raw.act,Raw.moving,Raw.Config.set,
    Raw.continuing,if_true,Raw.phaseStep,List.getElem?_cons_zero,List.getElem?_cons_succ,
    List.getElem?_nil,decide_eq_true_eq]
  by_cases yes : 0 < left <;> simp only [again,yes,if_true,if_false] <;> rfl

theorem refused (src : Source x.inner x.j x.l)
    (paid : (after x ticks).ticks ≤ b.steps)
    (short : b.steps < (after x ticks).ticks + 4) (left : Nat) :
    (Raw.run Raw.machine p b (after x ticks) (replies left)).1 = .abort .steps := by
  let d : Raw.Budget := ⟨(after x ticks).ticks+4,b.depth⟩
  have done := control (p := p) (b := d) src ticks left (Nat.le_refl _)
  rcases Raw.runEither (cur := Raw.machine) (p := p) (c := after x ticks)
      (xs := replies left) (b := d) (d := b) (Nat.le_of_lt short) rfl with stop|same
  · exact stop
  · have bound := Raw.runBound paid (same.trans done)
    exact (Nat.not_le_of_gt short bound).elim

theorem recorded (x : Route) (lock : LockAt x.body) (ticks : Nat) :
    place Raw.machine (again x ticks 0).live.stack = 47 := by
  obtain ⟨loc,hit⟩ := lock
  simp only [again,Nat.lt_irrefl,if_false,EchoStart.cursor,EchoStart.Body.inside,Raw.Full.place,hit,
    Option.map_some,Option.getD_some]

def residual (x : Route) (total : Raw.Budget) : Raw.Budget :=
  ⟨total.steps - ((before x).ticks+1),total.depth - (x.saved.length+1)⟩

theorem remaining {total : Raw.Budget} (paid : (before x).ticks < total.steps)
    (room : x.saved.length+1 < total.depth) :
    budget (parent x) (residual x total) = total := by
  cases total
  simp only [budget,Raw.Nesting.budget,residual,parent,Raw.Budget.mk.injEq] at *
  constructor <;> omega

#print axioms recorded
#print axioms remaining
#print axioms invokeStep
#print axioms control
#print axioms refused
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
