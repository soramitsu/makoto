import HostMixedShutdownJointRuntime

/-! Apply the rolling-clock criterion to all awake Echo requests
    of the installed policy. Keep the original driver outside the
    supported observation function. Replay uses the request's real
    tape and oracle, including at shallow depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Projection
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

def Prefixes (p : Schema.Program) (pick : Profiles.Policy) (minimum extra : Nat)
    (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ tape o,
    Pass p (actual a o tape) (Both.fromPolicy pick a) minimum (extra+1) worker

def Obligations (bs : List UInt8) (p : Schema.Program) (pick : Profiles.Policy)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) :=
  (∀ a, Awake a → a.next = 0 → ∀ tape o,
    Remaining p (actual a o tape) (Both.fromPolicy pick a) minimum (extra+1) worker) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    let req := actual a o tape
    Runtime p req (prior obs a) (Dispatch.read bs req))

theorem allCallers (read : Raw.decodeAll bs = some p)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (pass : Prefixes p pick minimum extra worker) :
    AtZero bs p (Resuming.driver pick p minimum extra worker prior) ↔
      Obligations bs p pick minimum extra worker prior := by
  constructor
  · intro safe
    refine ⟨?_,?_⟩
    · intro a awake zero tape o
      have run := safe a awake zero emptyObs tape o
      rw [Resuming.atCaller awake] at run
      exact (runtime read awake.1 code entry (pass a awake zero tape o)).mp run
    intro a awake zero obs other tape o
    have run := safe a awake zero obs tape o
    simp only [Resuming.driver,dif_neg other] at run
    exact run
  rintro ⟨here,elsewhere⟩ a awake zero obs tape o
  by_cases same : obs = emptyObs
  · subst obs
    rw [Resuming.atCaller awake]
    exact (runtime read awake.1 code entry (pass a awake zero tape o)).mpr
      (here a awake zero tape o)
  simp only [Resuming.driver,dif_neg same]
  exact elsewhere a awake zero obs same tape o

theorem certified (receipt : Receipts.Listener.verify bs observer profile bytes rows =
      some (doc,p,packet,ls))
    (start : Startup.check p = true)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (pass : Prefixes p pick minimum extra worker) :
    Certified bs p (relative (Resuming.driver pick p minimum extra worker prior)) ↔
      Obligations bs p pick minimum extra worker prior := by
  obtain ⟨table,_,source,_⟩ := Receipts.Listener.checked receipt
  exact (Offset.absolute source start _).trans (allCallers table.decoded code entry pass)

#print axioms allCallers
#print axioms certified
end Projection
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
