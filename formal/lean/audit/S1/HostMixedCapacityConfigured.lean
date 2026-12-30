import HostMixedCounterConfigured
import HostMixedCapacityRoutes

/-! Compose the verified Echo receipt with the actual configurable
    scheduler. The two grants lead to retry paths on the original
    service tape, without assuming a fixed entry clock. -/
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

def Pending (pick : Profiles.Policy) (p : Schema.Program) (minimum extra : Nat)
    (worker : Raw.Budget) (prior : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → 3 ≤ a.budget.depth → ∀ tape o,
    let service := Both.fromPolicy pick a
    Capacity.Response.tasks p (actual a o tape) service a.budget.depth minimum (extra+1)
      worker (Clock.renew p service minimum (extra+1) worker)) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, (obs ≠ emptyObs ∨ a.budget.depth = 2) → ∀ tape o,
    Shallow.Wrap.tasks p (actual a o tape)
      (Offset.Alone.configured pick p minimum extra worker prior obs a))

theorem afterSetup (ok : Capacity.ready p = true) (lower : Minimum.checked p = true)
    (a : HostReserve.VC.Input) (awake : Awake a) (o : Heap.Oracle) (tape : Machine.Tape emptyObs)
    (wide : 7 ≤ extra+1) (pick : Profiles.Policy) (minimum : Nat)
    (worker : Raw.Budget) (prior : Drivers) :
    let service := Both.fromPolicy pick a
    Both.tasks p (actual a o tape) service
      (Offset.Alone.configured pick p minimum extra worker prior emptyObs a) ↔
    Capacity.Response.tasks p (actual a o tape) service a.budget.depth minimum (extra+1)
      worker (Clock.renew p service minimum (extra+1) worker) := by
  intro service
  have caller : Profiles.caller a := ⟨awake.1,awake.2.1⟩
  have driver : Offset.Alone.configured pick p minimum extra worker prior emptyObs a =
      Listener.Configured.install p a.budget.depth minimum (extra+1) worker
        (Clock.renew p service minimum (extra+1) worker) :=
    issuedAt (pick := pick) (p := p) (worker := worker) (minimum := minimum)
      (extra := extra) (prior := prior) caller a.budget.steps (inputsAt 1)
  rw [driver]
  exact Capacity.Response.tasksIff ok lower wide

theorem routes {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (ready : Shallow.Wrap.checked p = true) (ok : Capacity.ready p = true)
    (lower : Minimum.checked p = true) (wide : 7 ≤ extra+1) (pick : Profiles.Policy)
    (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let base := Offset.Alone.configured pick p minimum extra worker prior
    Certified bs p (relative base) ↔ Pending pick p minimum extra worker prior := by
  have check : Counter.checked p = true := by
    simp only [Capacity.ready,Capacity.checked,Bool.and_eq_true] at ok
    exact ok.1.1.1
  refine (certified (extra := extra) receipt ready check (by omega) pick minimum worker prior).trans ?_
  refine and_congr ?_ Iff.rfl
  constructor
  · intro all a awake zero depth tape o
    exact (afterSetup ok lower a awake o tape wide pick minimum worker prior).mp
      (all a awake zero depth tape o)
  intro all a awake zero depth tape o
  exact (afterSetup ok lower a awake o tape wide pick minimum worker prior).mpr
    (all a awake zero depth tape o)

#print axioms afterSetup
#print axioms routes
end Reader.Limit.Decision.FirstWrap.Counter.Configured
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
