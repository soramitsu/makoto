import HostTypedExitSchedule
import HostTypedExitSharp
import HostTypedEntrySource

/-! Derive the delay law from the generated obligations without a
    receipt. In a pool of returning frames, use the exact last
    possible retirement to connect the time bound to the heap. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}


open Tasks.Shutdown

theorem retirement {obs : Machine.Obs} {base : Driver obs} {pool : Pool obs}
    {entry q : Node obs} {s : S1.Frame}
    (start : Tasks.Reachable base (Tasks.initial 10 entry) (.running pool))
    (stable : Tasks.Shutdown.Stable base pool (Raw.Full.number 0 .U8))
    (proof : ∀ u, Tasks.Reachable base (.running pool) (.running u) → ExitFrames.Pending p base u q s)
    (ready : Tasks.Shutdown.Ready base pool) :
    (∀ k, Tasks.Shutdown.Ends base pool (Raw.Full.number 0 .U8) k ↔ Tasks.Shutdown.live pool ≤ k) ∧
    ∃ u, Tasks.Shutdown.Delay base (Tasks.Shutdown.live pool - 1) pool u ∧ ExitFrames.Idle u ∧
      (ExitFrames.Closing q.aux →
        ExitFrames.result u.cells (ExitFrames.written u q s) = (u.cells.put 2 none).put 1 none) ∧
      ∀ dest, Tasks.Step base (.running u) dest → dest = .exit (Raw.Full.number 0 .U8) := by
  have pos := Tasks.Shutdown.positive (Tasks.Selection.Terminal.Search.bounded start) (stable _ .refl).1
  obtain ⟨u,path,alone⟩ := retireAll (n := Tasks.Shutdown.live pool - 1) ready start stable (by omega)
  have idle : ExitFrames.Idle u := fun i t v ne active => ne (alone i t v active)
  have final := proof u (Tasks.Shutdown.reach path)
  exact ⟨fun _ => Tasks.Shutdown.sharp ready start stable, u,path,idle,
    fun closing => final.collected closing idle,fun _ => final.unique idle⟩

theorem exitDrivers (law : Enforced bs p t ids fid r) : ForDrivers p ids fid (fun d => ExitBound bs p d fid) := by
  rcases law.2.2 with ⟨none,any⟩ | ⟨one,index,opening,service⟩
  · exact .inl ⟨none,fun d => deadlineOf (any d).1.1⟩
  exact .inr ⟨one,index,opening,fun size wide policy floor =>
    deadlineOf (service size wide policy floor).1.1⟩

theorem exitSource (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : Evaluations.calls p r ids = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    (Generated.AllGoals p t → Uniform.Contract p r ∧ ForDrivers p ids fid (fun d => ExitBound bs p d fid)) := by
  obtain ⟨same,made,_,prove⟩ := Uniform.contract ok checks
  exact ⟨same,made,fun goals => ⟨(prove goals).2,exitDrivers (prove goals).1⟩⟩

open CoreVC.Native
theorem exitArchive {target : Single.Target} {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}
    (ok : Single.check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    Generated.AllGoals p t ∧ ForDrivers p ids fid (fun d => ExitBound bs p d fid) := by
  obtain ⟨_,_,goals,_,checked,_⟩ := Uniform.archived ok
  exact ⟨goals,exitDrivers checked⟩

#print axioms retirement
#print axioms exitDrivers
#print axioms exitSource
#print axioms exitArchive
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
