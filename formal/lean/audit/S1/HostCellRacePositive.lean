import HostCellRaceQuiet
import HostCellPrefixProgram

/-! Any admitted positive first receive on the original budget.
    At the second worker firing the locked cell can be inspected in
    either scheduling order. Its payload is the initial statistics. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Worker.Joint.Single (cells)
open Nested.After.Minimum

abbrev system (p : Schema.Program) (t : Tape) (o : Heap.Oracle) :=
  driver p (Prefix.action p) t o

variable {p : Schema.Program} {bs : List UInt8} {s : Chain} {f : Func}
  {z child w : Start} {body : EchoStart.Body} {sp : Span}

theorem positive [Meaning] (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true)
    (d : Child.Dispatch p f body z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p f body sp) (tape : Tape) (o : Heap.Oracle)
    (pos : 0 < (WorkerTurn.first (Positive.withTape w tape)).status) :
    ∃ v, ∀ a : Table, a.tasks.read 2 = some (.live 14 w) →
      a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ →
      LastTwo (system p tape o) a v := by
  obtain ⟨v,first,cost,name,held,stop⟩ :=
    Prefix.prefixMove inspected ok (Positive.replay d tape) worker pos
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
  have tick : w.ctrl.ticks = 1 := by rw [eq]; rfl
  have start : (system p tape o).dispatch w = .next v := by
    rw [system,driver,Choices.forward d]
    simp [service,tick,first]
  have action : (system p tape o).dispatch v = (Prefix.machine p).dispatch v := by
    rw [system,later (by omega),Prefix.machine,Positive.forwarded held name cost,
      Positive.forwarded held name cost]
  refine ⟨v,?_⟩
  intro a slot old
  constructor
  · intro out
    rw [enabled slot start]
    constructor
    · intro run; cases run; rfl
    · rintro rfl; exact .next
  · intro out
    have live : (a.resume 2 14 v).tasks.read 2 = some (.live 14 v) := rfl
    rw [chosen (m := system p tape o) (k := Prefix.machine p) live rfl action]
    exact stop a old out

#print axioms positive

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
