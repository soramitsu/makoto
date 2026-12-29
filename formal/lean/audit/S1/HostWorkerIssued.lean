import HostWorkerSupply

/-! Check the retry listener's additional launches as well as the
    guarded base machine. Any fresh worker must pass provision on its
    first successful selection. A refusal stays a fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
open Dispatch.Rules.Levels.Rounds (BirthAction provision)
variable {a : HostBox.Request emptyObs} {minimum slice k : Nat} {o : Heap.Oracle}

def Issues (p : Schema.Program) (q : Start) (act : Mutex.Act) :=
  Supplies p act ∧ BirthAction p q act

theorem offers (base : Issues p q (m.dispatch q)) :
    Issues p q ((Listener.offer p 3 minimum slice m).dispatch q) := by
  simp only [Listener.offer]
  split
  · split
    · rename_i ok
      have issued := Cycle.launched ok
      split
      · exact ⟨freshLaunch issued,rfl,issued.child⟩
      exact ⟨trivial,trivial⟩
    exact base
  exact base

theorem issued (q : Start) :
    Issues p q ((service p a minimum slice b k o).dispatch q) := by
  have base : Issues p q ((Clock.renew p a minimum slice b).dispatch q) :=
    ⟨checkedSupply (a := recap a (Clock.allowedUntil minimum slice q)),
      (Clock.renewRules p a minimum slice b).birth q⟩
  have ok := offers (minimum := minimum) (slice := slice) base
  simp only [service,Constructor.machine,Constructor.driver,Constructor.fallback,
    Listener.listener,Listener.serve]
  repeat' first | exact ok | exact ⟨trivial,trivial⟩ | split

theorem Fresh.dispatch (ready : Fresh p q) (code : clearEntry p = true)
    (a : HostBox.Request emptyObs) (minimum slice : Nat) (b : Raw.Budget)
    (k : Nat) (o : Heap.Oracle) :
    (service p a minimum slice b k o).dispatch q =
      match provision p b q with
      | some w => .next w
      | none => .fault .invalid := by
  obtain ⟨fid,empty⟩ := ready.initial code
  have skip : Growth.admission p q = none := by simp [Growth.admission,fid,guard]
  have early : q.ctrl.ticks < 38 := by rw [ready.tick];decide
  simp only [service,Constructor.machine,Constructor.driver,Constructor.fallback,
    Constructor.make,wrapper,empty,Option.bind_eq_bind,Option.bind_none,
    Listener.unchanged early]
  simp [Clock.renew,Clock.checkedMachine,Constructor.machine,Constructor.driver,Constructor.make,
    empty,Constructor.fallback,wrapper,Clock.unchanged (show q.ctrl.live.fid ≠ 10 by rw [fid];decide),
    Dispatch.Rules.Levels.Rounds.workerTail,Echo.choices,ready.left,ready.right,Growth.connected,
    skip,Dispatch.Rules.Levels.Rounds.service,ready.held,ready.tick]
  cases provision p b q <;> rfl

#print axioms offers
#print axioms issued
#print axioms Fresh.dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
