import HostMixedReplayInputs

/-! Use a single reference execution per initial state and tape.
    Only an unrecognized run falls back to the previous entry test. -/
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

def review (p : Schema.Program) (base : Drivers) (a : HostReserve.VC.Input)
    (tape : Machine.Tape obs) (cap : Nat) : Prop :=
  match capture p (reference a tape cap) with
  | some r =>
    ∀ f c t, Boot p (reference a tape cap) f c t →
      ∀ n i, 1 < n → 1 < i → ∀ o, jobsAt p a base tape r o n i f t
  | none =>
    ∀ n, 1 < n → ∀ o,
      let z := budgets a n n
      residual p base z o tape (Dispatch.start p (actual z o tape))

def Reviews (bs : List UInt8) (p : Schema.Program) (base : Drivers) (cap : Nat) :=
  ∀ a, Awake a → a.next = 0 → a.fuel = 2 → a.budget.steps = 2 →
    ∀ obs tape, ¬ Recorded bs p obs a tape → review p base a tape cap

variable {cap : Nat}

theorem useReview (active : Awake a) (h : review p base (budgets a 2 2) tape cap)
    (o : Heap.Oracle) :
    Runtime p (actual a o tape) (base obs a) (Dispatch.start p (actual a o tape)) := by
  unfold review at h
  split at h
  · rename_i r ran
    apply (exactJobs (base := base) ran o a.fuel a.budget.steps).mpr
    exact fun f c t start => h f c t start _ _ active.2.2.2.2 active.2.2.2.1 o
  · exact covers active (h a.fuel active.2.2.2.2 o)

theorem reviews (dec : Raw.decodeAll bs = some p) (cap : Nat) :
    OutsideAtZero bs p base ↔ Reviews bs p base cap := by
  constructor
  · intro safe a active zero _ _ obs tape miss
    unfold review
    split
    · rename_i r ran
      intro f c t boot n i fuel room o
      have h := safe (budgets a n i) (awakeBudgets active fuel room)
        zero obs tape (missingBudgets miss n i) o
      simp only [Dispatch.read,EchoLock.decodeExact,dec] at h
      exact (exactJobs (base := base) ran o n i).mp h f c t boot
    intro n fuel o
    exact (allClocks dec).mp safe (budgets a n n) (awakeBudgets active fuel fuel)
      zero rfl obs tape (missingBudgets miss n n) o
  intro h a active zero obs tape miss o
  simp only [Dispatch.read,EchoLock.decodeExact,dec]
  exact useReview active (h (budgets a 2 2) (awakeBudgets active (by decide) (by decide))
    zero rfl rfl obs tape (missingBudgets miss 2 2)) o

open Answers.Prefix

theorem completeCases (ok : echo bs = some p) (ready : check p = true)
    {minimum extra : Nat} (room : 57 ≤ minimum) (paid : 13 ≤ extra+1)
    (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) (cap : Nat) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
      Reviews bs p base cap :=
  (retryCertificate ok ready room paid pick worker prior).trans
    (and_congr Iff.rfl (reviews (Transcript.checked ok).1 cap))


#print axioms useReview
#print axioms reviews
#print axioms completeCases
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
