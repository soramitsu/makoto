import HostIssuedPairRelease
import HostGrantedPreserveTransport
import HostGrantedPreserveLocal

/-! Connect the projected initial prefix and every subsequent
    selection to the exact worker theorem on the original handoff. -/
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

theorem extend {a b x : PoolState emptyObs}
    (path : Tasks.Reachable m a b) (rest : Tasks.Reachable m b x) :
    Tasks.Reachable m a x := by
  induction rest with
  | refl => exact path
  | step _ fire ih => exact .step ih fire

theorem resumedWorkers (first : Tasks.Reachable m (Tasks.initial 10 q) (.running r))
    (pairs : Exact m q) (large : 2 ≤ i) : Returns m r i := by
  intro a b v w tag path _ live fire out
  have hit := extend first (Tasks.Reachable.step path (.schedule live fire))
  exact ⟨pairs b hit i (by omega) tag w out,by intro h;omega⟩

theorem maintained (both : Both o)
    (start : setup (system p pick minimum slice o) q = some r)
    (pairs : Exact (system p pick minimum slice o) q)
    (parent : Returns (system p pick minimum slice o) r 1) :
    Stable (system p pick minimum slice o) r := by
  obtain ⟨_,frames,_,all⟩ := opened start both
  exact stable frames (issues (p := p)) launched parent
    (fun _ large => resumedWorkers (Sweep.project (all 0)) pairs large)

#print axioms extend
#print axioms resumedWorkers
#print axioms maintained
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
