import HostTaskGrowthReplay
import HostTaskCycleDriver

/-! Give priority to all previously handled actions. If this
    dispatcher reports a limit, consult the raw clock before attempting
    a checked cycle step. The extension never reopens a spent state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant inputsAt)
open Coverage (replayed)
open Coverage.EchoLimit (fixedInput turns)
variable {yes allow : Bool} {q v : Mutex.Start} {r t : Mutex.Table}


variable {worker : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine} {act : Mutex.Act}

def retry (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (q : Mutex.Start) : Mutex.Act :=
  match m.dispatch q with
  | .fault .limit =>
    if spent Raw.machine b q.ctrl then .fault .limit
    else (Cycle.extra p b q).getD (.fault .limit)
  | action => action

def fill (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) : Mutex.Machine :=
  {m with dispatch := retry p b m}

theorem preserve (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) :
    Extends m (fill p b m) := by
  refine ⟨rfl,?_⟩
  intro q ok
  simp only [fill,retry]

theorem realLimit (stop : m.dispatch q = .fault .limit)
    (spentAt : spent Raw.machine b q.ctrl = true) :
    (fill p b m).dispatch q = .fault .limit := by
  simp [fill,retry,stop,spentAt]

theorem progress (hit : (fill p b m).dispatch q = act) (changed : act ≠ m.dispatch q) :
    m.dispatch q = .fault .limit ∧ spent Raw.machine b q.ctrl = false ∧
    Cycle.Turn p b q act ∧ ∀ k : Mutex.Machine, OnReplies p b k q act := by
  by_cases bad : m.dispatch q = .fault .limit
  · have useful : act ≠ .fault .limit := by rw [← bad]; exact changed
    cases time : spent Raw.machine b q.ctrl with
    | true => exact False.elim (useful (hit.symm.trans (realLimit bad time)))
    | false =>
      cases a : Cycle.extra p b q with
      | none => simp [fill,retry,bad,time,a] at hit; exact False.elim (useful hit.symm)
      | some x =>
        simp [fill,retry,bad,time,a] at hit
        cases hit
        exact ⟨bad,rfl,Cycle.turn a,fun _ => (Cycle.turn a).tracked⟩
  exact False.elim (changed (hit.symm.trans ((preserve _ _ _).keep q bad)))

abbrev recovered (p : Schema.Program) := fill p allowance (increased p allowance)
abbrev fresh (p : Schema.Program) := machine p allowance grant (recovered p)

theorem compatible (p : Schema.Program) : Extends (current p) (fresh p) :=
  (preserve p allowance (increased p allowance)).through p allowance grant


#print axioms preserve
#print axioms realLimit
#print axioms progress
#print axioms compatible
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
