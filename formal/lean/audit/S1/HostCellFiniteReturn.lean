import HostCellFiniteEnding

/-! On the completed count, the code after the comparison has a
    break, two drops in order and an ordinary zero return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def enough : Raw.Budget := ⟨132,3⟩

abbrev Ctrl := Raw.Config Raw.Window

inductive Command where
  | leave
  | drop (site index : Nat)
  | success
  deriving DecidableEq

def command (s : Schema.Stmt) : Option Command :=
  match s with
  | ⟨.Break 0,71,_⟩ => some .leave
  | ⟨.Drop ⟨i,[]⟩,site,_⟩ => some (.drop site i)
  | ⟨.Return (some (.Const (.Int "0" .U8))),76,_⟩ => some .success
  | _ => none

def here (c : Ctrl) : Option Command := do
  let .block w :: _ := c.live.stack | none
  let (stmt,_) ← Raw.machine.fetch w
  command stmt

def stepAt (lim : Raw.Budget) (p : Schema.Program) (c : Ctrl) := Raw.step Raw.machine p lim {} c

def releaseAt (lim : Raw.Budget) (p : Schema.Program) (f : Func) (q : Start) : Option Ctrl := do
  guard (here q.ctrl == some .leave)
  let a := stepAt lim p q.ctrl
  guard (a.status == .running)
  guard (here a.state == some (.drop 74 17))
  guard (EchoClose.dropSlot f 17 == some 17)
  let b := stepAt lim p a.state
  guard (b.status == .running)
  guard (here b.state == some (.drop 75 12))
  guard (EchoClose.dropSlot f 12 == some 12)
  let c := stepAt lim p b.state
  guard (c.status == .running)
  guard (here c.state == some .success)
  let d := stepAt lim p c.state
  guard (d.status == .returned && d.state.ticks == lim.steps)
  return d.state

abbrev release := releaseAt enough

def returned (p : Schema.Program) (q : Start) : Bool :=
  match HostLive.Machine.perform p q.data.host (.Return (some (.Const (.Int "0" .U8)))) with
  | .ok ⟨v,_,some value⟩ => value == number 0 .U8 && Calls.finish p v.calls value
  | _ => false

def nextAt (lim : Raw.Budget) (p : Schema.Program) (c : Ctrl) := (stepAt lim p c).state
def ops : List Raw.Advice := [{},{},{},{}]

variable {p : Schema.Program} {f : Func} {q : Start} {last : Ctrl}

structure EndedAt (lim : Raw.Budget) (p : Schema.Program) (f : Func) (q : Start) (last : Ctrl) : Prop where
  leave : here q.ctrl = some .leave
  counter : here (nextAt lim p q.ctrl) = some (.drop 74 17)
  atomic : EchoClose.dropSlot f 17 = some 17
  lock : here (nextAt lim p (nextAt lim p q.ctrl)) = some (.drop 75 12)
  mutex : EchoClose.dropSlot f 12 = some 12
  value : here (nextAt lim p (nextAt lim p (nextAt lim p q.ctrl))) = some .success
  run : Raw.run Raw.machine p lim q.ctrl ops = (.returned,last)
  ticks : last.ticks = lim.steps
  answer : ∃ v advice, HostLive.Machine.perform p q.data.host
      (.Return (some (.Const (.Int "0" .U8)))) =
      .ok ⟨v,advice,some (number 0 .U8)⟩ ∧ Calls.finish p v.calls (number 0 .U8) = true

abbrev Ended := EndedAt enough

theorem ended {lim : Raw.Budget} (ran : releaseAt lim p f q = some last) (ok : returned p q = true) :
    EndedAt lim p f q last := by
  simp only [releaseAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,leave,_,one,_,counter,_,atomic,_,two,_,lock,_,mutex,_,three,_,value,_,
    ⟨done,ticks⟩,rfl⟩ := ran
  refine ⟨leave,counter,atomic,lock,mutex,value,?_,ticks,?_⟩
  · unfold stepAt at *
    simp only [ops,Raw.run,one,two,three,done,Raw.continuing,if_true,Bool.false_eq_true,
      if_false]
  · unfold returned at ok
    split at ok <;> try contradiction
    rename_i v a result event
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,finish⟩ := ok
    exact ⟨v,a,event,finish⟩

#print axioms ended
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
