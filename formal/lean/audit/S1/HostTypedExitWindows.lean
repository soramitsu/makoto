import HostTypedExitWaiting
import HostTypedExit

/-! Reuse the same accepted Windows pair and frame check. After an
    enabled exit, revisiting any later running pool reuses the exact
    parent and drop answer, including a retained refusal record. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
namespace ExitFrames


open HostReserve.VC (actual)
open Passage.Frontier

def Waiting (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers)
    (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      let m := Constructor.machine p b oracle (drivers obs a)
      fid = 10 ∧ ∀ r, Tasks.Reachable m (Tasks.initial fid x) (.running r) →
        Tasks.Step m (.running r) (.exit (number 0 .U8)) →
          ∃ q s, ∀ u, Tasks.Reachable m (.running r) (.running u) → Pending p m u q s

theorem After.waiting {bs : List UInt8} {p : Schema.Program} {drivers : Coverage.Drivers}
    {fid : Nat} (h : After bs p drivers fid) :
    Waiting bs p drivers fid := by
  intro next input b obs world fuel oracle tape a x hit
  obtain ⟨id,law⟩ := h next input b obs world fuel oracle tape x hit
  subst fid
  exact ⟨rfl,fun _ reach done => pending law reach done⟩

#print axioms After.waiting
end ExitFrames

namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

theorem releaseWaiting
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (words : ids = [10] → ListenerFrames.check p = true) :
    (ids = [] ∧ ∀ drivers, ExitFrames.Waiting bs p drivers fid) ∨
    (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
      ∀ policy floor, ExitFrames.Waiting bs p
        (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) fid) := by
  rcases releaseExit ok words with ⟨none,all⟩|⟨only,start,opening,service⟩
  · exact .inl ⟨none,fun d => (all d).2.waiting⟩
  exact .inr ⟨only,start,opening,fun policy floor => (service policy floor).2.waiting⟩

#print axioms releaseWaiting
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
