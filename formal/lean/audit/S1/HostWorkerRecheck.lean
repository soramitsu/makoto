import HostWorkerActivate
import HostWorkerProfile

/-! Recheck a refused initial call with the decoded waiter and
    worker's budget. Preserve every other action, including faults at
    all later sites. The change can only produce a checked continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (CellOps)

def amend (p : Schema.Program) (b : Raw.Budget) (q : Start) : Mutex.Act → Mutex.Act
  | .fault .invalid => match activate p b q with
    | some w => .next w
    | none => .fault .invalid
  | step => step

def enable (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) : Mutex.Machine :=
  {m with dispatch := fun w => amend p b w (m.dispatch w)}

theorem possible (q : Start) (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) :
    (enable p b m).dispatch q = m.dispatch q ∨
    m.dispatch q = .fault .invalid ∧ ∃ w,
      (enable p b m).dispatch q = .next w ∧ Activated p b q w := by
  simp only [enable,amend]
  split
  · rename_i miss
    split
    · exact .inr ⟨miss,_,rfl,activated (by assumption)⟩
    exact .inl miss.symm
  exact .inl rfl

theorem rechecked (rejected : m.dispatch q = .fault .invalid)
    (ok : activate p b q = some v) : (enable p b m).dispatch q = .next v ∧ Activated p b q v := by
  exact ⟨by simp [enable,rejected,amend,ok],activated ok⟩

theorem ListenerRules.enableWorker (law : ListenerRules p b m) :
    ListenerRules p b (enable p b m) := by
  refine ⟨law.code,law.entry,?_,?_,?_⟩
  · intro w fresh
    rcases possible w p b m with same|⟨_,z,step,h⟩
    · rw [same];exact law.first w fresh
    exact .inr ⟨z,step,h.valid⟩
  · intro w run
    rcases possible w p b m with same|⟨_,_,_,h⟩
    · rw [same];exact law.later w run
    have := h.fresh.1
    rw [run.actor] at this
    contradiction
  intro w
  rcases possible w p b m with same|⟨_,_,step,_⟩
  · rw [same];exact law.birth w
  rw [step]
  exact ⟨trivial,trivial⟩

theorem enableCells (ops : CellOps p b m) : CellOps p b (enable p b m) := by
  intro w
  rcases possible w p b m with same|⟨_,_,step,_⟩
  · rw [same];exact ops w
  rw [step]
  exact ⟨trivial,trivial⟩

#print axioms possible
#print axioms rechecked
#print axioms ListenerRules.enableWorker
#print axioms enableCells

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
