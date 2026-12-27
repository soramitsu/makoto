import EchoProgramRelease
import EchoStatsRun
import HostEchoShutdown
import HostEchoLockStep

/-! Require the generated questions, the launch counter and the callback
    step on one program. Progress at the lock requires typed live operands.
    The shutdown test needs aligned histories and a non-wrapping count. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoProgram
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def boundaries (bs : List UInt8) :=
  release bs && EchoCounter.Accepted.verify bs && EchoLockStep.verifyBytes bs && StatsRun.verifyBytes bs

structure Boundaries (p : Schema.Program) : Prop where
  questions : Release p
  counters : StatsRun.Bundle p
  listener : ∃ f events, EchoCounter.Accepted.Linked p f events
  worker : ∃ f x stmt next, EchoLockStep.Site p f x stmt next ∧
    stmt = ⟨EchoLock.kind,47,stmt.span⟩ ∧ EchoLockStep.Progress p f x stmt next

theorem linked {bs : List UInt8} (ok : boundaries bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Boundaries p := by
  simp only [boundaries,Bool.and_eq_true] at ok
  obtain ⟨p,same,questions⟩ := certified ok.1.1.1
  obtain ⟨q,f,events,a,listener⟩ := EchoCounter.Accepted.linked ok.1.1.2
  obtain ⟨r,g,x,stmt,next,_,b,site,read,progress⟩ := EchoLockStep.checked ok.1.2
  obtain ⟨s,_,c,counters⟩ := StatsRun.checked ok.2
  have record := (same s).mp ((c s).mpr rfl)
  subst s
  have left := (same q).mp ((a q).mpr rfl)
  have right := (same r).mp ((b r).mpr rfl)
  subst q
  subst r
  exact ⟨p,same,questions,counters,⟨f,events,listener⟩,⟨g,x,stmt,next,site,read,progress⟩⟩

#print axioms linked
end Makoto.S1.HostLive.StaticFlow.EchoProgram
