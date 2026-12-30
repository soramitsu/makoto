import HostMixedShallowDuties
import HostMixedCapacityConfigured

/-! Install the two-frame result at the actual observation. Keep
    the deeper capacity obligations and the duties at every other
    observation, including every unrecorded tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}

open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (inputsAt)
open Offset ServiceRows ServiceRows.Discharged.Binding
open QuestionText
variable {bs : List UInt8} {extra : Nat}

theorem installed (ok : Counter.checked p = true)
    (a : HostReserve.VC.Input) (awake : Awake a) (two : a.budget.depth = 2)
    (o : Heap.Oracle) (tape : Machine.Tape emptyObs) (wide : 3 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let d := Offset.Alone.configured pick p minimum extra worker prior emptyObs a
    Wrap.tasks p (actual a o tape) d ↔
      tasks p (actual a o tape) (Counter.Both.fromPolicy pick a) d := by
  have caller : Profiles.caller a := ⟨awake.1,awake.2.1⟩
  have driver : Offset.Alone.configured pick p minimum extra worker prior emptyObs a =
      serving p (Counter.Both.fromPolicy pick a) a.budget.depth minimum (extra+1) worker .configured :=
    issuedAt (pick := pick) (p := p) (worker := worker) (minimum := minimum)
      (extra := extra) (prior := prior) caller a.budget.steps (inputsAt 1)
  rw [driver]
  exact tasksIff (mode := .configured) (req := actual a o tape)
    (service := Counter.Both.fromPolicy pick a) (level := a.budget.depth)
    (worker := worker) (minimum := minimum) ok awake.1 two wide rfl

def Cases (pick : Profiles.Policy) (p : Schema.Program) (base : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → a.budget.depth = 2 → ∀ tape o,
    tasks p (actual a o tape) (Counter.Both.fromPolicy pick a) (base emptyObs a)) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    Wrap.tasks p (actual a o tape) (base obs a))

def Pending (pick : Profiles.Policy) (p : Schema.Program) (minimum extra : Nat)
    (worker : Raw.Budget) (prior : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → 3 ≤ a.budget.depth → ∀ tape o,
    let service := Counter.Both.fromPolicy pick a
    Counter.Capacity.Response.tasks p (actual a o tape) service a.budget.depth minimum (extra+1)
      worker (Clock.renew p service minimum (extra+1) worker)) ∧
  Cases pick p (Offset.Alone.configured pick p minimum extra worker prior)

theorem refineCases (ok : Counter.checked p = true) (wide : 3 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    Counter.Configured.Pending pick p minimum extra worker prior ↔
      Pending pick p minimum extra worker prior := by
  refine and_congr Iff.rfl ?_
  constructor
  · intro safe
    exact ⟨fun a awake zero two tape o =>
      (installed ok a awake two o tape wide pick minimum worker prior).mp
        (safe a awake zero emptyObs (.inr two) tape o),
      fun a awake zero obs other => safe a awake zero obs (.inl other)⟩
  rintro ⟨small,others⟩ a awake zero obs here tape o
  by_cases same : obs = emptyObs
  · subst obs
    have two := here.resolve_left (fun ne => ne rfl)
    exact (installed ok a awake two o tape wide pick minimum worker prior).mpr
      (small a awake zero two tape o)
  exact others a awake zero obs same tape o

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (ready : Wrap.checked p = true) (ok : Counter.Capacity.ready p = true)
    (lower : Minimum.checked p = true) (wide : 7 ≤ extra+1) (pick : Profiles.Policy)
    (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let base := Offset.Alone.configured pick p minimum extra worker prior
    Certified bs p (relative base) ↔ Pending pick p minimum extra worker prior := by
  have check : Counter.checked p = true := by
    simp only [Counter.Capacity.ready,Counter.Capacity.checked,Bool.and_eq_true] at ok
    exact ok.1.1.1
  exact (Counter.Configured.routes receipt ready ok lower wide pick minimum worker prior).trans
    (refineCases (extra := extra) check (by omega) pick minimum worker prior)

#print axioms installed
#print axioms refineCases
#print axioms certified
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
