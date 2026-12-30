import HostTypedExitCycle

/-! Clocks may reject excess work and wrappers may refuse allocation.
    Neither path can manufacture a zero-valued listener result. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ExitFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


variable {kind : Tasks.Kind}

theorem choose : Nonzero (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split
  · trivial
  next hit =>
    rw [denied hit]
    exact (by decide : number 2 .U8 ≠ number 0 .U8)
  trivial

theorem tail : Nonzero ((Rounds.workerTail p a worker).dispatch q) := by
  simp only [Rounds.workerTail,Echo.choices]
  split
  · exact choose
  split
  · exact choose
  simp only [Growth.connected]
  split
  · trivial
  simp only [Rounds.service]
  split
  · split <;> trivial
  exact cycle

theorem bound (h : Nonzero act) : Nonzero (Clock.bound b q n act).action := by
  unfold Clock.bound
  split
  · trivial
  split
  · trivial
  exact h

theorem ordinary (h : Nonzero act) : Nonzero (Clock.ordinary b q act).action := by
  unfold Clock.ordinary
  split
  · trivial
  · exact bound h
  · exact bound h
  split
  · trivial
  exact h

theorem option : Nonzero (Clock.option p b q kind).action := by
  generalize eq : (Clock.option p b q kind).action = a
  cases a <;> try trivial
  obtain ⟨_,hit,_⟩ := Clock.optionReturn eq
  rw [denied hit]
  exact (by decide : number 2 .U8 ≠ number 0 .U8)

theorem classify (h : Nonzero act) : Nonzero (Clock.classify p b q act).action := by
  unfold Clock.classify
  split
  · exact h
  split
  · trivial
  split
  · exact option
  split
  · exact option
  exact ordinary h

theorem machine (old : Nonzero (m.dispatch q)) :
    Nonzero ((Constructor.machine p b o m).dispatch q) := by
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback]
  split
  · trivial
  split
  · trivial
  exact old

theorem renew : Nonzero ((Clock.renew p a minimum slice worker).dispatch q) :=
  machine (b := (recap a (Clock.allowedUntil minimum slice q)).budget) (o := a.oracle)
    (m := Clock.checkedTail p (recap a (Clock.allowedUntil minimum slice q)) worker)
    (classify tail)

#print axioms choose
#print axioms tail
#print axioms bound
#print axioms ordinary
#print axioms option
#print axioms classify
#print axioms machine
#print axioms renew
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
