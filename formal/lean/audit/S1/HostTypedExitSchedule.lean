import HostTypedExitCost
import HostTypedExitWindows
import HostTypedExitLast

/-! The handoff safety proof excludes faults independently of the
    bound on later worker schedules. Thus the only obstruction to
    finishing within n transitions is an actual delay of length n. -/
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



open HostReserve.VC (actual)
variable {drivers : Coverage.Drivers}

def ExitBound (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers)
    (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      let m := Constructor.machine p b oracle (drivers obs a)
      fid = 10 ∧ ∀ pool, Tasks.Reachable m (Tasks.initial fid x) (.running pool) →
        Tasks.Step m (.running pool) (.exit (Raw.Full.number 0 .U8)) →
          (∃ q s, ∀ u, Tasks.Reachable m (.running pool) (.running u) → ExitFrames.Pending p m u q s) ∧
          Tasks.Shutdown.Stable m pool (Raw.Full.number 0 .U8) ∧
          (∀ k, Tasks.Shutdown.Ends m pool (Raw.Full.number 0 .U8) k ↔ ¬∃ u, Tasks.Shutdown.Delay m k pool u) ∧
          ∀ pay, Tasks.Shutdown.Funded m pay pool → Tasks.Shutdown.Ends m pool (Raw.Full.number 0 .U8) (Tasks.Shutdown.sum pay pool + 1)

theorem deadlineOf (ok : WithExit bs p ids drivers fid) : ExitBound bs p drivers fid := by
  intro next input b obs world fuel oracle tape a x hit base
  obtain ⟨id,waiting⟩ := ok.2.waiting next input b obs world fuel oracle tape x hit
  obtain ⟨_,_,f,_,_,_,_,_,law⟩ := ok.1.1.1.1
  have checked := ((law next input).1 b obs world fuel oracle tape).2.1
  change Typed.Clock.Package.Classified bs p ids (actual a oracle tape) f (drivers obs a) at checked
  unfold Typed.Clock.Package.Classified at checked
  rw [hit] at checked
  obtain ⟨_,_,_,_,_,_,_,_,_,_,safe⟩ := checked
  refine ⟨id,?_⟩
  intro pool reached enabled
  obtain ⟨q,s,all⟩ := waiting pool reached enabled
  have stable : Tasks.Shutdown.Stable base pool (Raw.Full.number 0 .U8) := by
    intro u later
    exact ⟨(all u later).enabled,fun why move =>
      safe _ (.step (Tasks.Shutdown.extend reached later) move) why rfl⟩
  exact ⟨⟨q,s,all⟩,stable,fun _ => Tasks.Shutdown.exactBound stable,fun _ => Tasks.Shutdown.deadline reached stable⟩

theorem boundedRelease
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (words : ids = [10] → ListenerFrames.check p = true) :
    (ids = [] ∧ ∀ d, ExitBound bs p d fid) ∨
    (ids = [10] ∧ fid = 10 ∧ ∀ policy floor, ExitBound bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) fid) := by
  rcases releaseExit ok words with ⟨none,all⟩|⟨only,start,_,service⟩
  · exact .inl ⟨none,fun d => deadlineOf (all d)⟩
  exact .inr ⟨only,start,fun policy floor => deadlineOf (service policy floor)⟩

#print axioms deadlineOf
#print axioms boundedRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
