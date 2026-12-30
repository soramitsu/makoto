import HostMixedCounterDuties

/-! The receipt's installed policy supplies a service request at
    the caller depth. Keep the alternative driver cases unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Both
open FirstWrap.Counter
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}
    {g w : Schema.Func} {b : Raw.Budget} {o : Heap.Oracle}
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (inputsAt)
open Offset Offset.Ceiling Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText
variable {bs : List UInt8} {extra : Nat}

def fromPolicy (pick : Profiles.Policy) (a : HostReserve.VC.Input) :=
  actual a (Profiles.selected pick a) (inputsAt 1)

theorem installed (ok : Counter.checked p = true)
    (a : HostReserve.VC.Input) (awake : Awake a) (depth : a.budget.depth = 3)
    (o : Heap.Oracle) (tape : Machine.Tape emptyObs) (wide : 3 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let d := serviceAt pick p minimum extra worker prior emptyObs a
    FirstWrap.duties p (actual a o tape) d ↔ tasks p (actual a o tape) (fromPolicy pick a) d := by
  have caller : Profiles.caller a := ⟨awake.1,awake.2.1⟩
  simp only [serviceAt,adapted,if_pos (And.intro caller depth)]
  rw [Profiles.installed prior a caller depth]
  exact tasksIff (mode := .recorded) (req := actual a o tape) (service := fromPolicy pick a)
    (level := 3) (worker := worker) (minimum := minimum) ok awake.1 wide rfl

def Cases (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → a.budget.depth = 3 →
    ∀ tape, ¬ Recorded bs p emptyObs a tape → ∀ o,
      tasks p (actual a o tape) (fromPolicy pick a) (base emptyObs a)) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, (obs ≠ emptyObs ∨ a.budget.depth ≠ 3) →
    ∀ tape, ¬ Recorded bs p obs a tape → ∀ o,
      Shallow.Wrap.tasks p (actual a o tape) (base obs a))

theorem refineCases (ok : Counter.checked p = true) (wide : 3 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    FirstWrap.Service.Cases bs p base ↔ Cases pick bs p base := by
  intro base
  refine and_congr ?_ Iff.rfl
  constructor
  · intro safe a live zero depth tape miss o
    exact (installed ok a live depth o tape wide pick minimum worker prior).mp
      (safe a live zero depth tape miss o)
  intro safe a live zero depth tape miss o
  exact (installed ok a live depth o tape wide pick minimum worker prior).mpr
    (safe a live zero depth tape miss o)

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (check : Shallow.Wrap.checked p = true) (accept : Counter.checked p = true)
    (room : 57 ≤ minimum) (paid : 13 ≤ extra+1)
    (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Cases pick bs p base := by
  exact (FirstWrap.Service.certified ok check (options accept) room paid pick worker prior).trans
    (and_congr Iff.rfl (refineCases (extra := extra) accept (by omega) pick minimum worker prior))

#print axioms installed
#print axioms refineCases
#print axioms certified
end Reader.Limit.Decision.FirstWrap.Counter.Both
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
