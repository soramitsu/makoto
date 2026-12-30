import HostMixedPollingDuties

/-! For a verified listener receipt and the installed resuming
    policy, replace the initial scheduler obligations by the two
    post-launch pools. Preserve the original observation domain. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {pick : Profiles.Policy} {prior : Drivers} {k : Nat} {bs : List UInt8}

def Pending (pick : Profiles.Policy) (p : Schema.Program) (minimum k : Nat)
    (worker : Raw.Budget) (prior : Drivers) : Prop :=
  (∀ a, Awake a → a.next = 0 → ∀ tape o,
    Duties p (actual a o tape) (Both.fromPolicy pick a) a.budget.depth minimum (k+1) worker) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    Shallow.Wrap.tasks p (actual a o tape) (prior obs a))

theorem certified {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (shape : Shallow.Wrap.checked p = true) (ok : Capacity.ready p = true)
    (lower : Minimum.checked p = true) (checks : check p = true) (extra : suffix p = true)
    (calls : supports p = true) (close : closing p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 19 ≤ k+1) :
    Certified bs p (relative (Resuming.driver pick p minimum k worker prior)) ↔
      Pending pick p minimum k worker prior := by
  refine (Resuming.certified receipt shape ok lower (by omega : 7 ≤ k+1)).trans ?_
  refine and_congr ?_ Iff.rfl
  constructor
  · intro safe a awake zero tape oracle
    exact (allDepths ok checks extra calls close space wide).mp (safe a awake zero tape oracle)
  intro safe a awake zero tape oracle
  exact (allDepths ok checks extra calls close space wide).mpr (safe a awake zero tape oracle)

#print axioms certified
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
