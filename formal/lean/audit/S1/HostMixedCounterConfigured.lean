import HostMixedCounterCertificate
import HostMixedSoloConfigured

/-! Install the listener that measures the actual startup clock.
    Cover every reply tape and depth at the empty observation,
    including those already used by the fixed-clock profiles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Configured
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Offset Offset.Alone ServiceRows ServiceRows.Discharged.Binding
open QuestionText
variable {p : Schema.Program} {bs : List UInt8} {extra : Nat}

theorem installed (ok : Counter.checked p = true)
    (a : HostReserve.VC.Input) (awake : Awake a) (depth : 3 ≤ a.budget.depth)
    (o : Heap.Oracle) (tape : Machine.Tape emptyObs) (wide : 3 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let d := Offset.Alone.configured pick p minimum extra worker prior emptyObs a
    Shallow.Wrap.tasks p (actual a o tape) d ↔
      Both.tasks p (actual a o tape) (Both.fromPolicy pick a) d := by
  have caller : Profiles.caller a := ⟨awake.1,awake.2.1⟩
  have driver : Offset.Alone.configured pick p minimum extra worker prior emptyObs a =
      serving p (Both.fromPolicy pick a) a.budget.depth minimum (extra+1) worker .configured :=
    issuedAt (pick := pick) (p := p) (worker := worker) (minimum := minimum)
      (extra := extra) (prior := prior) caller a.budget.steps (inputsAt 1)
  rw [driver]
  exact (FirstWrap.dutiesIff (mode := .configured) (req := actual a o tape)
    (service := Both.fromPolicy pick a) (level := a.budget.depth)
    (worker := worker) (minimum := minimum) (Both.options ok) awake.1 depth wide).trans
    (Both.tasksIff (mode := .configured) ok awake.1 wide rfl)

def Cases (pick : Profiles.Policy) (p : Schema.Program) (base : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → 3 ≤ a.budget.depth → ∀ tape o,
    Both.tasks p (actual a o tape) (Both.fromPolicy pick a) (base emptyObs a)) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, (obs ≠ emptyObs ∨ a.budget.depth = 2) → ∀ tape o,
    Shallow.Wrap.tasks p (actual a o tape) (base obs a))

theorem allInputs (source : echo bs = some p) (ready : Shallow.Wrap.checked p = true)
    (ok : Counter.checked p = true) (wide : 3 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let base := Offset.Alone.configured pick p minimum extra worker prior
    AtZero bs p base ↔ Cases pick p base := by
  intro base
  constructor
  · intro safe
    refine ⟨?_,?_⟩
    · intro a awake zero depth tape o
      apply (installed ok a awake depth o tape wide pick minimum worker prior).mp
      exact (Shallow.Wrap.active source ready awake.1 awake.2.1 awake.2.2.1 _).mp
        (safe a awake zero emptyObs tape o)
    · intro a awake zero obs _ tape o
      exact (Shallow.Wrap.active source ready awake.1 awake.2.1 awake.2.2.1 _).mp
        (safe a awake zero obs tape o)
  rintro ⟨main,rest⟩ a awake zero obs tape o
  apply (Shallow.Wrap.active source ready awake.1 awake.2.1 awake.2.2.1 _).mpr
  by_cases same : obs = emptyObs
  · subst obs
    by_cases depth : 3 ≤ a.budget.depth
    · exact (installed ok a awake depth o tape wide pick minimum worker prior).mpr
        (main a awake zero depth tape o)
    have live := awake.2.2.1
    exact rest a awake zero emptyObs (.inr (by omega)) tape o
  exact rest a awake zero obs (.inl same) tape o

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (ready : Shallow.Wrap.checked p = true) (ok : Counter.checked p = true)
    (wide : 3 ≤ extra+1) (pick : Profiles.Policy) (minimum : Nat)
    (worker : Raw.Budget) (prior : Drivers) :
    let base := Offset.Alone.configured pick p minimum extra worker prior
    Certified bs p (relative base) ↔ Cases pick p base := by
  obtain ⟨_,_,source,_⟩ := Receipts.Listener.checked receipt
  have test := (Bool.and_eq_true_iff.mp (Decision.required
    (Shallow.facts (Shallow.Wrap.facts ready).1).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  exact (Offset.absolute source start _).trans
    (allInputs source ready ok wide pick minimum worker prior)

#print axioms installed
#print axioms allInputs
#print axioms certified
end Reader.Limit.Decision.FirstWrap.Counter.Configured
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
