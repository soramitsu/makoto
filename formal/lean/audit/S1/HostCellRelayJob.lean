import HostCellRelayParent
import HostCellRaceProgram

/-! Worker progress with a shared closure. Carry the pair of rights
    through each action, including the atomic continuation. A successful
    return must discharge both auxiliary slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def Holds (q : Start) := q.aux = Child.rights cells.mu cells.atom

inductive Job (p : Schema.Program) (m : Mutex.Machine) : Start → Prop where
  | next {q v : Start} (held : Holds q) (move : m.dispatch q = .next v) (tail : Job p m v) :
      Job p m q
  | stop {q : Start} (held : Holds q)
      (spent : ∀ a : Table, a.tasks.read 2 = some (.live 14 q) →
        a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ → Race.Picks m a 2 (.fault .limit)) :
      Job p m q
  | increment {q v : Start} (held : Holds q) (add : Race.Increment m q v)
      (saved : Holds v) (cleared : WorkerTurn.quietExit p v = some (fun _ => none)) :
      Job p m q

variable {p : Schema.Program} {m : Mutex.Machine} {q v : Start} {a : Table}

theorem Job.held (job : Job p m q) : Holds q := by cases job <;> assumption

theorem Job.refs (job : Job p m q) (name : Nat → Nat) :
    (Owners.view name).stack q = Owners.pair name := by
  have rights : q.aux = Child.rights cells.mu cells.atom := job.held
  simp only [Owners.view,Mutex.Lifetime.owners,rights]
  rfl

theorem forward (slot : a.tasks.read 2 = some (.live 14 q))
    (move : m.dispatch q = .next v) : Race.Picks m a 2 (.running (a.resume 2 14 v)) := by
  intro out
  rw [Race.enabled slot move]
  constructor
  · intro run; cases run; rfl
  · rintro rfl; exact .next

private theorem unchanged (slot : a.tasks.read 2 = some (.live 14 q)) :
    a.resume 2 14 q = a := by
  change Tasks.Pool.mk (Tasks.Table.mk a.tasks.next _) a.cells =
    Tasks.Pool.mk (Tasks.Table.mk a.tasks.next a.tasks.read) a.cells
  congr 2
  funext i
  by_cases h : i = 2
  · subst i; exact slot.symm
  simp only [if_neg h]

variable {bs : List UInt8} {s : Mutex.Chain} {g : Func}
    {z child w : Start} {body : EchoStart.Body} {sp : Span}

theorem positive [Meaning] (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true)
    (d : Child.Dispatch p g body z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p g body sp) (tape : Race.Tape) (o : Heap.Oracle)
    (pos : 0 < (WorkerTurn.first (Positive.withTape w tape)).status) :
    Job p (Race.system p tape o) w := by
  obtain ⟨v,first,cost,name,held,stop⟩ :=
    Prefix.prefixMove inspected ok (Positive.replay d tape) worker pos
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
  have tick : w.ctrl.ticks = 1 := by rw [eq]; rfl
  have start : (Race.system p tape o).dispatch w = .next v := by
    rw [Race.system,Race.driver,Choices.forward d]
    simp [Race.service,tick,first]
  have action : (Race.system p tape o).dispatch v = (Prefix.machine p).dispatch v := by
    rw [Race.system,Race.later (by omega),Prefix.machine,Positive.forwarded held name cost,
      Positive.forwarded held name cost]
  refine .next d.held.2 start (.stop held ?_)
  intro a slot old out
  rw [Race.chosen (m := Race.system p tape o) (k := Prefix.machine p) slot rfl action]
  have result := stop a old out
  rwa [unchanged slot] at result

#print axioms Job.held
#print axioms Job.refs
#print axioms forward
#print axioms positive
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
