import HostWorkerJointCandidates

/-! Check each live slot separately. A runnable sibling must not
    hide a failed call. Only a parked main task may be suspended.
    An ordinary spawn must admit the refusal and grant. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

def suspended (s : Joint) (i : Nat) :=
  i == 1 && decide (s.main.wait = .park none) && s.main.wake.isNone &&
    s.main.result.isNone

def answered (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (i : Nat) (w : Start) :=
  suspended s i ||
    (i == 1 && (zero p d m s || (sleep p d s 0).isSome || (resume p d s).isSome)) ||
    (notify p b m s i).isSome ||
    (Segments.grants (m.dispatch w)).all (fun g => (turn p b m s i g).isSome)

def allLive (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  (List.range s.pool.tasks.next).all fun i =>
    match s.pool.tasks.read i with
    | some (.live _ w) => answered p b d m s i w
    | _ => true

def Responds (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  ∀ i tag w, s.pool.tasks.read i = some (.live tag w) → answered p b d m s i w = true

theorem live_iff (rows : Roster s.pool) :
    allLive p b d m s = true ↔ Responds p b d m s := by
  rw [allLive,List.all_eq_true]
  constructor
  · intro checked i tag w live
    simpa only [live] using checked i (List.mem_range.mpr (rows.active live).2.1)
  intro resp i _
  split
  · exact resp i _ _ (by assumption)
  · rfl

theorem dormant (off : suspended s i = true) :
    i = 1 ∧ s.main.wait = .park none ∧
    (∀ g, turn p b m s i g = none) ∧ resume p d s = none ∧ (∀ now, sleep p d s now = none) := by
  simp only [suspended,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at off
  obtain ⟨⟨⟨rfl,wait⟩,_⟩,_⟩ := off
  exact ⟨rfl,wait,fun g => (blocked (yes := g) (now := 0) (budget := d) wait).1,
    (blocked (yes := false) (now := 0) (base := m) (b := b) wait).2.1,
    fun now => (blocked (yes := false) (base := m) (b := b) wait).2.2⟩


#print axioms live_iff
#print axioms dormant
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
