import HostCellRaceReturn
import HostCellPositiveProgram

/-! Fix the worker's host tape at its first service action.
    The initial pool, allocation choices and path to dispatch are
    unchanged. The ordinary parser reads the retained tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Worker.Joint.Single (cells)
abbrev Tape := HostLive.Machine.Tape emptyObs

def service (p : Schema.Program) (parse : Positive.Parser) (tape : Tape) (q : Start) :=
  Positive.handle p parse (if q.ctrl.ticks == 1 then Positive.withTape q tape else q)

abbrev driver (p : Schema.Program) (parse : Positive.Parser) (tape : Tape) (o : Heap.Oracle) :=
  Choices.machine p o (service p parse tape)

variable {p : Schema.Program} {w : Start} {parse : Positive.Parser} {o : Heap.Oracle} {tape : Tape}
  {m k : Mutex.Machine} {a : Table} {out : State} {act : Act}

theorem transport (equal : m.wrap = k.wrap) (fire : Tasks.Fire m a 2 14 act out) :
    Tasks.Fire k a 2 14 act out := by
  cases fire with
  | next => exact .next
  | host ok => exact .host ok
  | fault => exact .fault
  | exit main => exact .exit main
  | finish worker => exact .finish worker
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join done => exact .join done
  | newCell => exact .newCell
  | intoInner found => exact .intoInner found
  | withLock found ran => exact .withLock found ran
  | lockFault found ran => exact .lockFault found ran
  | atomic found => rw [equal]; exact .atomic found

theorem chosen (slot : a.tasks.read 2 = some (.live 14 w))
    (equal : m.wrap = k.wrap) (same : m.dispatch w = k.dispatch w) :
    Chosen m a 2 out ↔ Chosen k a 2 out := by
  constructor
  · rintro ⟨_,_,live,fire⟩
    cases Option.some.inj (live.symm.trans slot)
    rw [same] at fire
    exact ⟨_,_,slot,transport equal fire⟩
  · rintro ⟨_,_,live,fire⟩
    cases Option.some.inj (live.symm.trans slot)
    rw [← same] at fire
    exact ⟨_,_,slot,transport equal.symm fire⟩

theorem later (cost : w.ctrl.ticks ≠ 1) :
    (driver p parse tape o).dispatch w = (Positive.host p o parse).dispatch w := by
  simp only [driver,Positive.host,Choices.machine]
  unfold Choices.route
  split <;> simp [service,cost]

theorem enabled (slot : a.tasks.read 2 = some (.live 14 w)) (dispatch : m.dispatch w = act) :
    Chosen m a 2 out ↔ Tasks.Fire m a 2 14 act out := by
  subst act
  constructor
  · rintro ⟨_,_,live,fire⟩
    cases Option.some.inj (live.symm.trans slot)
    exact fire
  · intro fire
    exact ⟨_,_,slot,fire⟩

#print axioms transport
#print axioms later

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
