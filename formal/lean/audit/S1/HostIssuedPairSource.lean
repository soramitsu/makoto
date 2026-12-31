import HostIssuedPairResume

/-! The paired entry supplies the worker invariant from the
    original request. After setup the remaining return condition is
    local to slot one. It does not quantify over worker selections. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant inputsAt)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Wrappers (Exact)
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated

variable {ds : Choices} {xf yf : Bytes} {xs ys : List Bytes} {left right : Ofuda.Header}

variable {prelude : Bytes} {n : Nat} {x y : Ofuda.Files.Ledger}

theorem releasedPairs
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : Entry.inspect bs = some (p,s)) :
    Agreed bs p pick minimum slice o s ∧
    Exact (system p pick minimum slice o) s.first.before := by
  obtain ⟨goal,_,_,_⟩ := WindowsPair.releaseIff.mp ok
  have pair := (WindowsPair.readScheduled (WindowsPair.readBound
    (WindowsPair.readGoals goal).1).1).1
  have yes : Agreed bs p pick minimum slice o s := agreed pair hit
  rcases WindowsPair.releasePairs ok with ⟨none,_⟩ | ⟨_,_,_,every⟩
  · contradiction
  have exactPairs := (every pick minimum).2
  refine ⟨yes,?_⟩
  exact (exactPairs root.next root.input root.budget emptyObs root.world root.fuel o
    (inputsAt 1) _ yes.2).2

theorem releasedSchedules
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : Entry.inspect bs = some (p,s)) (both : Both o)
    (start : setup (system p pick minimum slice o) s.first.before = some r)
    (parent : Returns (system p pick minimum slice o) r 1) :
    Agreed bs p pick minimum slice o s ∧
    ∀ t, Tasks.Reachable (system p pick minimum slice o) (.running r) (.running t) →
      RecordedAt (system p pick minimum slice o) o s.first.before t := by
  obtain ⟨agreed,owners⟩ := releasedPairs (pick := pick) (minimum := minimum) (o := o) ok hit
  exact ⟨agreed,every start both (maintained both start owners parent)⟩

#print axioms releasedPairs
#print axioms releasedSchedules
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
