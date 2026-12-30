import HostMixedShutdownPassageBalanceFork
import HostMixedShutdownWorkerThree

/-! Successful mutex replies preserve the debt for every old cell.
    The source callback has just three possible charges. The same
    three continuations establish worker readiness and accounting. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open Mutex.Accept.Continuous

namespace Passage.Frontier
open Mutex.Accept

namespace ListenerSteps

namespace Balance

variable {p : Schema.Program} {worker : Raw.Budget} {m : Mutex.Machine}
    {w v : Mutex.Start} {n cap : Nat} {d : Continuous.Lock} {flag : Bool}

theorem Job.three (hit : Continuous.inspect p worker n w = some d)
    (one : d.request.id = 1) (go : m.dispatch w = Continuous.dispatch p worker n w)
    (low : Job m (Continuous.back d 21) flag)
    (mid : Job m (Continuous.back d 22) flag)
    (high : Job m (Continuous.back d 23) flag) : Job m w flag := by
  simp only [Continuous.dispatch,hit,one] at go
  refine .lock go ?_
  intro old oracle write x paid
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural (Continuous.reached hit).recognized
  simp only [Continuous.call,Continuous.pay] at paid
  split at paid <;> try contradiction
  rename_i out ran
  split at paid <;> try contradiction
  cases paid
  rw [Continuous.resumes]
  have bounds := EchoLock.Record.Clock.ticks shape ran
  unfold EchoLock.Record.Clock.Range at bounds
  have split : out.state.ticks = 21 ∨ out.state.ticks = 22 ∨ out.state.ticks = 23 := by omega
  rcases split with eq|eq|eq
  · rw [eq];exact low
  · rw [eq];exact mid
  · rw [eq];exact high

theorem Reports.three (hit : Continuous.inspect p worker n w = some d)
    (one : d.request.id = 1) (go : m.dispatch w = Continuous.dispatch p worker n w)
    (low : Reports p worker m cap (Continuous.back d 21))
    (mid : Reports p worker m cap (Continuous.back d 22))
    (high : Reports p worker m cap (Continuous.back d 23)) : Reports p worker m cap w :=
  ⟨Workers.three hit one go low.1 mid.1 high.1,
    fun pos => Job.three hit one go (low.2 pos) (mid.2 pos) (high.2 pos)⟩

theorem Reports.next (go : m.dispatch w = .next v)
    (later : Reports p worker m cap v) : Reports p worker m cap w :=
  ⟨.resume go later.1,fun pos => .next go (later.2 pos)⟩

#print axioms Job.three
#print axioms Reports.three
#print axioms Reports.next
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
