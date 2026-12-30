import HostMixedShallowRoutes

/-! The configured listener owes the same reply rule at every
    admitted depth. The two-frame case keeps the reader frame
    test and starts from the trimmed parent. -/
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
open FirstWrap.Counter
open FirstWrap.Counter.Capacity
open Listener.Configured (install openAt)
variable {m : Mutex.Machine}

open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (inputsAt)
open Offset ServiceRows ServiceRows.Discharged.Binding
open QuestionText
variable {bs : List UInt8} {extra : Nat}

def Residual (pick : Profiles.Policy) (p : Schema.Program) (minimum extra : Nat)
    (worker : Raw.Budget) (prior : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → 3 ≤ a.budget.depth → ∀ tape o,
    let service := Both.fromPolicy pick a
    Response.tasks p (actual a o tape) service a.budget.depth minimum (extra+1)
      worker (Clock.renew p service minimum (extra+1) worker)) ∧
  (∀ a, Awake a → a.next = 0 → a.budget.depth = 2 → ∀ tape o,
    let service := Both.fromPolicy pick a
    arrivals p (actual a o tape) service a.budget.depth minimum (extra+1)
      worker (Clock.renew p service minimum (extra+1) worker)) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    Wrap.tasks p (actual a o tape) (prior obs a))

theorem atTwo (ok : Capacity.ready p = true) (lower : Minimum.checked p = true)
    (a : HostReserve.VC.Input) (awake : Awake a) (two : a.budget.depth = 2)
    (o : Heap.Oracle) (tape : Machine.Tape emptyObs) (wide : 7 ≤ extra+1)
    (pick : Profiles.Policy) (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let service := Both.fromPolicy pick a
    Choice.tasks p (actual a o tape) service
      (Offset.Alone.configured pick p minimum extra worker prior emptyObs a) ↔
    arrivals p (actual a o tape) service a.budget.depth minimum (extra+1)
      worker (Clock.renew p service minimum (extra+1) worker) := by
  intro service
  have caller : Profiles.caller a := ⟨awake.1,awake.2.1⟩
  have driver : Offset.Alone.configured pick p minimum extra worker prior emptyObs a =
      install p a.budget.depth minimum (extra+1) worker
        (Clock.renew p service minimum (extra+1) worker) :=
    issuedAt (pick := pick) (p := p) (worker := worker) (minimum := minimum)
      (extra := extra) (prior := prior) caller a.budget.steps (inputsAt 1)
  rw [driver]
  exact arrivalsIff ok lower two wide

theorem routes {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (ready : Wrap.checked p = true) (ok : Capacity.ready p = true)
    (lower : Minimum.checked p = true) (wide : 7 ≤ extra+1) (pick : Profiles.Policy)
    (minimum : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let base := Offset.Alone.configured pick p minimum extra worker prior
    Certified bs p (relative base) ↔ Residual pick p minimum extra worker prior := by
  refine (Choice.certified receipt ready ok lower wide pick minimum worker prior).trans ?_
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro safe a awake zero two tape o
      exact (atTwo ok lower a awake two o tape wide pick minimum worker prior).mp
        (safe a awake zero two tape o)
    intro safe a awake zero two tape o
    exact (atTwo ok lower a awake two o tape wide pick minimum worker prior).mpr
      (safe a awake zero two tape o)
  constructor
  · intro safe a awake zero obs other tape o
    have kept := safe a awake zero obs other tape o
    rw [Offset.Alone.retained (.inl other)] at kept
    exact kept
  intro safe a awake zero obs other tape o
  rw [Offset.Alone.retained (.inl other)]
  exact safe a awake zero obs other tape o

#print axioms atTwo
#print axioms routes
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
