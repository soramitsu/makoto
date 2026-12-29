import HostMixedReplayBounds
import HostCellEntryRecorded

/-! Vary the two ordinary budgets independently. No assumption on
    the initial world, input oracle or host observation is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
open Entry.Transcript (Report capture agrees adjust both required replace unused Matches view)
variable {a : HostReserve.VC.Input} {tape : Machine.Tape obs} {r : Report obs}
    {base : Drivers}

def budgets (a : HostReserve.VC.Input) (n i : Nat) :=
  {Profiles.atStep a i with fuel := n}

theorem awakeBudgets (h : Awake a) (fuel : 1 < n) (steps : 1 < i) :
    Awake (budgets a n i) :=
  ⟨h.1,h.2.1,h.2.2.1,steps,fuel⟩

theorem recordedBudgets (h : Recorded bs p obs a tape) (n i : Nat) :
    Recorded bs p obs (budgets a n i) tape := by
  cases h with
  | matchTape k _ _ read same => exact .matchTape k n i read same

theorem missingBudgets (miss : ¬ Recorded bs p obs a tape) (n i : Nat) :
    ¬ Recorded bs p obs (budgets a n i) tape :=
  fun h => miss (recordedBudgets h a.fuel a.budget.steps)

def reference (a : HostReserve.VC.Input) (tape : Machine.Tape obs) (cap : Nat) :=
  actual (budgets a cap cap) (fun _ => false) tape

def jobsAt (p : Schema.Program) (a : HostReserve.VC.Input) (base : Drivers)
    (tape : Machine.Tape obs) (r : Report obs) (o : Heap.Oracle) (n i : Nat)
    (f : Schema.Func) (t : Store) : Prop :=
  r.length ≤ n → Entry.Transcript.required r ≤ i → r.result = none →
    let x := budgets a n i
    let z := actual x o tape
    Runtime p z (base obs x) (.handoff (atBoundary r tape a.next (HostBox.start z f t).stock))

variable {cap : Nat}
theorem exactJobs (seen : capture p (reference a tape cap) = some r)
    (o : Heap.Oracle) (n i : Nat) :
    let x := budgets a n i
    let z := actual x o tape
    Runtime p z (base obs x) (Dispatch.start p z) ↔
      ∀ f c t, Boot p (reference a tape cap) f c t → jobsAt p a base tape r o n i f t := by
  obtain ⟨g,d,u,boot,eq⟩ := boundary seen (Entry.Transcript.originalTape seen) o a.next n i
  constructor
  · intro ok f c t start
    cases Option.some.inj (boot.2.1.symm.trans start.2.1)
    cases Option.some.inj (boot.2.2.2.symm.trans start.2.2.2)
    exact (eq _).mp ok
  intro jobs
  exact (eq _).mpr (jobs g d u boot)


#print axioms awakeBudgets
#print axioms recordedBudgets
#print axioms missingBudgets
#print axioms exactJobs
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
