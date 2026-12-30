import HostMixedShallowRoutes
import HostCellOptionResumed

/-! Install the return path inside the configurable listener.
    Keep the original policy at other observations and account for
    both real allocation choices at every active caller depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Resuming
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Offset Offset.Alone ServiceRows ServiceRows.Discharged.Binding
open QuestionText
variable {p : Schema.Program} {bs : List UInt8} {extra : Nat}

noncomputable def driver (pick : Profiles.Policy) (p : Schema.Program)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) : Drivers := by
  classical
  exact fun obs a =>
    if h : obs = emptyObs then
      if Profiles.caller a then
        h.symm ▸ serving p (Both.fromPolicy pick a) a.budget.depth minimum
          (extra+1) worker .resuming
      else prior obs a
    else prior obs a

variable {minimum : Nat} {worker : Raw.Budget} {pick : Profiles.Policy} {prior : Drivers}

theorem atCaller {a : HostReserve.VC.Input} (awake : Awake a) :
    driver pick p minimum extra worker prior emptyObs a =
      serving p (Both.fromPolicy pick a) a.budget.depth minimum (extra+1) worker .resuming := by
  have caller : Profiles.caller a := ⟨awake.1,awake.2.1⟩
  simp [driver,caller]

theorem allocated (ok : Capacity.ready p = true) : Counter.checked p = true := by
  simp only [Capacity.ready,Capacity.checked,Bool.and_eq_true] at ok
  exact ok.1.1.1

def outcome (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  if req.budget.depth = 2 then
    Shallow.Choice.arrivals p req service level minimum slice worker
      (OptionStep.returning p level minimum slice worker (Clock.renew p service minimum slice worker))
  else
    Capacity.Response.tasks p req service level minimum slice worker
      (OptionStep.returning p level minimum slice worker (Clock.renew p service minimum slice worker))

theorem installed (ok : Capacity.ready p = true) (lower : Minimum.checked p = true)
    (a : HostReserve.VC.Input) (awake : Awake a) (o : Heap.Oracle)
    (tape : Machine.Tape emptyObs) (wide : 7 ≤ extra+1) :
    Shallow.Wrap.tasks p (actual a o tape) (driver pick p minimum extra worker prior emptyObs a) ↔
      outcome p (actual a o tape) (Both.fromPolicy pick a) a.budget.depth minimum (extra+1) worker := by
  rw [atCaller awake]
  have enough : 3 ≤ extra+1 := by omega
  unfold outcome
  split
  next two =>
    refine (Shallow.Choice.tasksIff (mode := .resuming) (req := actual a o tape)
      (service := Both.fromPolicy pick a) (level := a.budget.depth)
      (worker := worker) (minimum := minimum) (allocated ok) awake.1 two enough rfl).trans ?_
    exact Shallow.Choice.arrivalsIff (level := a.budget.depth) (worker := worker)
      (minimum := minimum) (service := Both.fromPolicy pick a) ok lower two wide
  next other =>
    have deep : 3 ≤ (actual a o tape).budget.depth := by
      have active : 1 < (actual a o tape).budget.depth := awake.2.2.1
      omega
    refine (FirstWrap.dutiesIff (mode := .resuming) (req := actual a o tape)
      (service := Both.fromPolicy pick a) (level := a.budget.depth)
      (worker := worker) (minimum := minimum) (Both.options (allocated ok))
      awake.1 deep enough).trans ?_
    refine (Both.tasksIff (mode := .resuming) (req := actual a o tape)
      (service := Both.fromPolicy pick a) (level := a.budget.depth)
      (worker := worker) (minimum := minimum) (allocated ok) awake.1 enough rfl).trans ?_
    exact Capacity.Response.tasksIff (level := a.budget.depth) (worker := worker)
      (minimum := minimum) (service := Both.fromPolicy pick a) ok lower wide

def Pending (pick : Profiles.Policy) (p : Schema.Program) (minimum extra : Nat)
    (worker : Raw.Budget) (prior : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → ∀ tape o,
    outcome p (actual a o tape) (Both.fromPolicy pick a) a.budget.depth minimum (extra+1) worker) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    Shallow.Wrap.tasks p (actual a o tape) (prior obs a))

theorem allInputs (source : echo bs = some p) (ready : Shallow.Wrap.checked p = true)
    (ok : Capacity.ready p = true) (lower : Minimum.checked p = true) (wide : 7 ≤ extra+1) :
    AtZero bs p (driver pick p minimum extra worker prior) ↔
      Pending pick p minimum extra worker prior := by
  constructor
  · intro safe
    refine ⟨?_,?_⟩
    · intro a awake zero tape o
      apply (installed (prior := prior) ok lower a awake o tape wide).mp
      exact (Shallow.Wrap.active source ready awake.1 awake.2.1 awake.2.2.1 _).mp
        (safe a awake zero emptyObs tape o)
    · intro a awake zero obs other tape o
      have all := safe a awake zero obs tape o
      simp only [driver,dif_neg other] at all
      exact (Shallow.Wrap.active source ready awake.1 awake.2.1 awake.2.2.1 _).mp all
  rintro ⟨main,rest⟩ a awake zero obs tape o
  apply (Shallow.Wrap.active source ready awake.1 awake.2.1 awake.2.2.1 _).mpr
  by_cases same : obs = emptyObs
  · subst obs
    exact (installed ok lower a awake o tape wide).mpr (main a awake zero tape o)
  simp only [driver,dif_neg same]
  exact rest a awake zero obs same tape o

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (ready : Shallow.Wrap.checked p = true) (ok : Capacity.ready p = true)
    (lower : Minimum.checked p = true) (wide : 7 ≤ extra+1) :
    Certified bs p (relative (driver pick p minimum extra worker prior)) ↔
      Pending pick p minimum extra worker prior := by
  obtain ⟨_,_,source,_⟩ := Receipts.Listener.checked receipt
  have test := (Bool.and_eq_true_iff.mp (Decision.required
    (Shallow.facts (Shallow.Wrap.facts ready).1).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  exact (Offset.absolute source start _).trans (allInputs source ready ok lower wide)

#print axioms atCaller
#print axioms allocated
#print axioms installed
#print axioms allInputs
#print axioms certified
end Reader.Limit.Decision.FirstWrap.Counter.Resuming
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
