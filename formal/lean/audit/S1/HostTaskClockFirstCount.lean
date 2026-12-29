import HostTaskClockAdmittedBudget

/-! Recognize the service worker's first increment in the actual
    dispatch. It cannot run before task 2 exists. Its old value is
    supplied by the task table, including the zero seen before the
    first parent retry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {z : Delivery} {v : Mutex.Start} {minimum slice : Nat} {m : Mutex.Machine}
    {k : Raw.Full.Value → Mutex.Start} {r : Mutex.Table} {t : Choices.State}

def increment (m : Mutex.Machine) (z : Delivery) : Option (Raw.Full.Value → Mutex.Start) := do
  let .atomic 2 3 (.fetchAddWrap word cont) := m.dispatch z.service | none
  guard (word == EchoCounter.word 1)
  return cont

def counted (r : Mutex.Table) (k : Raw.Full.Value → Mutex.Start) :=
  EchoCounter.after r 2 14 2 3 .service (fun _ => k) 0

theorem incremented (seen : increment m z = some k) :
    m.dispatch z.service = .atomic 2 3 (EchoCounter.op .service (fun _ => k)) := by
  unfold increment at seen
  split at seen <;> try contradiction
  rename_i word cont act
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq,
    Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,rfl,rfl⟩ := seen
  exact act

theorem countedStep (seen : increment m z = some k)
    (wrap : m.wrap 3 = AtomicWords.add)
    (old : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩) :
    Tasks.Fire m r 2 14 (m.dispatch z.service) t ↔ t = .running (counted r k) := by
  rw [incremented seen]
  exact EchoCounter.transition wrap old

theorem countedState (r : Mutex.Table) (k : Raw.Full.Value → Mutex.Start) :
    (counted r k).tasks.read 2 = some (.live 14 (k (EchoCounter.word 0))) ∧
    (counted r k).tasks.read 1 = r.tasks.read 1 ∧
    (counted r k).cells.read 1 = r.cells.read 1 ∧
    (counted r k).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩ ∧
    (counted r k).tasks.next = r.tasks.next := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem firstCount (seen : increment m z = some k)
    (wrap : m.wrap 3 = AtomicWords.add) (zero : s.count = EchoCounter.word 0)
    (next : m.dispatch z.reply = .next z.parent) :
    let right := (z.fork s).resume 2 14 z.service
    Tasks.Step m (.running right) t ↔
      t = .running (z.both s) ∨ t = .running (counted right k) := by
  intro right
  have old : right.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
    rw [← zero];exact s.cells.2.1
  have row := ((z.pair s).right z.service).row (m := m) next (Eq.refl (m.dispatch z.service))
  rw [Choices.entered row,countedStep seen wrap old,Delivery.both,Relay.Schedule.exchange]


#print axioms incremented
#print axioms countedStep
#print axioms countedState
#print axioms firstCount
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
