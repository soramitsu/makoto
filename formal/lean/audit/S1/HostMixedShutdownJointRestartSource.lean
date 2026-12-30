import HostMixedShutdownJointRestartRuntime

/-! The receipt-backed obligation now uses only original handoff
    prefixes, first-park source evidence and ordinary failure
    classification. Every other observation retains the prior driver
    and its full Runtime judgment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

def Duties (bs : List UInt8) (p : Schema.Program) (pick : Profiles.Policy)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) :=
  (∀ a, Awake a → a.next = 0 → ∀ tape o,
    Test p (actual a o tape) (Both.fromPolicy pick a) minimum (extra+1) worker) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    let req := actual a o tape
    Runtime p req (prior obs a) (Dispatch.read bs req))

theorem allCallers (read : Raw.decodeAll bs = some p) (wide : 4 ≤ extra+1)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : Duties bs p pick minimum extra worker prior) :
    AtZero bs p (policy pick p minimum extra worker prior) := by
  intro a awake zero obs tape o
  by_cases same : obs = emptyObs
  · subst obs
    rw [atCaller awake]
    exact runtime read awake.1 wide code entry (ok.1 a awake zero tape o)
  simp only [policy,dif_neg same]
  exact ok.2 a awake zero obs same tape o

theorem certified (receipt : Receipts.Listener.verify bs observer profile bytes rows =
      some (doc,p,packet,ls))
    (start : Startup.check p = true) (wide : 4 ≤ extra+1)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : Duties bs p pick minimum extra worker prior) :
    Certified bs p (relative (policy pick p minimum extra worker prior)) := by
  obtain ⟨table,_,source,_⟩ := Receipts.Listener.checked receipt
  exact (Offset.absolute source start _).mpr (allCallers table.decoded wide code entry ok)

#print axioms allCallers
#print axioms certified
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
