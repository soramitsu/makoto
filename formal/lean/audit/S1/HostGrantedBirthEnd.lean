import HostGrantedBirthRelease
import HostGrantedListenerNoExit

/-! The checked handoff cannot exit on two grants. This conclusion
    alone does not establish progress at a running cut. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated


variable {xf yf prelude : Bytes} {xs ys : List Bytes} {n : Nat} {x y : Ofuda.Files.Ledger}


theorem noReturn
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : uncappedSetup bs pick minimum slice = some (p,s,r))
    (both : Both o) :
    let m := system p pick minimum slice o
    let init := Tasks.initial 10 s.first.before
    (∀ v, ¬ Tasks.Reachable m init (.exit v)) ∧
    ∀ test k, ¬ Tasks.Bound.finishes m test k init := by
  obtain ⟨read,tape,words,ready⟩ := fromSetup ok hit
  exact ⟨fun _ => noExit read both tape words ready,
    fun _ _ => unbounded read both tape words ready _ _⟩

#print axioms noReturn
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
