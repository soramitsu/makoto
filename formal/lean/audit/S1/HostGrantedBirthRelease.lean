import HostGrantedBirthService

/-! All running cuts from the original handoff. No separate
    preservation obligation remains for the parent or any worker. -/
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


open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint

theorem fromSetup
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : uncappedSetup bs pick minimum slice = some (p,s,r)) :
    startup bs pick minimum slice = some (p,s,r) ∧ Observation.accepts p = true ∧
    ListenerFrames.check p = true ∧ ListenerSeed p minimum slice r := by
  obtain ⟨source,wide,tape,policy⟩ := supportedListener ok
  obtain ⟨read,words,early⟩ := uncappedIff.mp hit
  exact ⟨read,tape,words,fun _ live => Handles.listener source read policy wide tape early live⟩

theorem uncappedPrefixes
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : uncappedSetup bs pick minimum slice = some (p,s,r))
    (both : Both o) :
    let m := system p pick minimum slice o
    Agreed bs p pick minimum slice o s ∧
    (∀ t, Tasks.Reachable m (Tasks.initial 10 s.first.before) (.running t) →
      BalanceAt m o s.first.before t) ∧
    ∀ t, Tasks.Reachable m (.running r) (.running t) → RecordedAt m o s.first.before t := by
  obtain ⟨read,tape,words,ready⟩ := fromSetup ok hit
  exact releasedPrefix ok read both (listenerReturns read both tape words ready)

#print axioms fromSetup
#print axioms uncappedPrefixes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
