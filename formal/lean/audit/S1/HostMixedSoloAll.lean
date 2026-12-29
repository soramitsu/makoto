import HostMixedSoloReview

/-! A uniform statement for the entire Echo input domain, with no
    distinguished descriptor, observer, environment or startup path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

open Ceiling (reference budgets atBoundary jobsAt)
open Entry.Transcript (capture Report)
variable {a : HostReserve.VC.Input} {tape : Machine.Tape obs} {base : Drivers}
    {cap steps : Nat}

def CheckAll (p : Schema.Program) (base : Drivers) (cap steps : Nat) :=
  ∀ a, Awake a → a.next = 0 → a.fuel = 2 → a.budget.steps = 2 →
    ∀ obs tape, Session p base a (obs := obs) tape cap steps

theorem fullClock (dec : Raw.decodeAll bs = some p) (safe : AtZero bs p base)
    (active : Awake a) (zero : a.next = 0) (o : Heap.Oracle) (tape : Machine.Tape obs) :
    Ceiling.residual p base a o tape (Dispatch.start p (actual a o tape)) := by
  have start := safe a active zero obs tape o
  simp only [Dispatch.read,EchoLock.decodeExact,dec] at start
  cases got : Dispatch.start p (actual a o tape) with
  | ordinary out =>
    rw [got] at start
    cases out <;> exact start
  | handoff q =>
    intro i pos enough
    have h := safe (Profiles.atStep a i) (Ceiling.awakeAt active pos) zero obs tape o
    obtain ⟨f,c,t,arrived⟩ := Dispatch.handoff.mp got
    have done : Dispatch.start p (actual (Profiles.atStep a i) o tape) = .handoff q :=
      Dispatch.handoff.mpr ⟨f,c,t,recapped (a := actual a o tape) (m := i) arrived enough⟩
    simp only [Dispatch.read,EchoLock.decodeExact,dec,done] at h
    exact h

theorem allInputs (dec : Raw.decodeAll bs = some p) :
    AtZero bs p base ↔ CheckAll p base cap steps := by
  constructor
  · intro safe a active zero _ _ obs tape
    apply (session active).mp
    unfold Ceiling.review
    split
    · rename_i report taken
      intro f c t boot n i fuel room o
      have h := safe (budgets a n i) (Ceiling.awakeBudgets active fuel room)
        zero obs tape o
      simp only [Dispatch.read,EchoLock.decodeExact,dec] at h
      exact (Ceiling.exactJobs (base := base) taken o n i).mp h f c t boot
    intro n fuel o
    exact fullClock dec safe (a := budgets a n n) (Ceiling.awakeBudgets active fuel fuel) zero o tape
  intro all a active zero obs tape o
  have act : Awake (budgets a 2 2) := Ceiling.awakeBudgets active (by decide) (by decide)
  have h := (session act).mpr (all _ act zero rfl rfl obs tape)
  simp only [Dispatch.read,EchoLock.decodeExact,dec]
  exact Ceiling.useReview active h o

theorem allBytes (ok : echo bs = some p) (ready : check p = true)
    (base : Drivers) (cap steps : Nat) :
    Certified bs p (relative base) ↔ CheckAll p base cap steps :=
  (absolute ok ready base).trans (allInputs (Transcript.checked ok).1)

theorem somePolicy (ok : echo bs = some p) (ready : check p = true) (cap steps : Nat) :
    (∃ drivers, Certified bs p drivers) ↔ ∃ base, CheckAll p base cap steps :=
  (existence ok ready).trans (exists_congr fun _ => allInputs (Transcript.checked ok).1)


#print axioms fullClock
#print axioms allInputs
#print axioms allBytes
#print axioms somePolicy
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
