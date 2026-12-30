import HostMixedObservationShutdown

/-! Initial setup keeps the projected tape, a receive consumes
    one reply, and a launch passes the current tape to both tasks.
    Compose these rules at the resuming listener driver. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex (generic)
open Mutex.Accept (runPathAt)
open Listener
open Mutex.Accept.Continuous
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle} {worker : Raw.Budget} {a : HostBox.Request emptyObs}
    {m : Mutex.Machine} {act : Mutex.Act} {u : Start} {level minimum slice : Nat}

theorem Stable.send (h : Stable q)
    (ok : Configured.send p b worker q = some (u,w)) :
    Kept (.spawn 14 w (Mutex.Accept.back u)) := by
  have sent := Configured.sent ok
  have ready := h.data sent.memory
  obtain ⟨_,_,_,_,_,run⟩ := sent.child
  exact ready.spawn (ready.relay run)

theorem Closed.configured (h : Closed m) (p : Schema.Program) (level minimum slice : Nat)
    (worker : Raw.Budget) : Closed (Configured.service p level minimum slice worker m) := by
  apply closed.mpr
  intro v start
  have other := closed.mp h v start
  simp only [Configured.service]
  split
  · exact other
  split
  next received => exact (start.dropAnswer (Configured.received received).tape.symm).next
  split
  next sent => exact start.send sent
  exact other

theorem Closed.install (h : Closed m) (p : Schema.Program) (level minimum slice : Nat)
    (worker : Raw.Budget) : Closed (Configured.install p level minimum slice worker m) := by
  apply closed.mpr
  intro v start
  simp only [Configured.install]
  split
  next opened =>
    split
    · exact (start.same (Configured.setup opened).2.2.kept.tape).next
    rfl
  exact closed.mp (h.configured p level minimum slice worker) v start

theorem Closed.resuming (h : Closed m) (p : Schema.Program) (level minimum slice : Nat)
    (worker : Raw.Budget) : Closed (OptionStep.route p level minimum slice worker m .resuming) :=
  (h.returning p level minimum slice worker).install p level minimum slice worker

theorem resumingClosed (base : ∀ j, Closed (Cycle.driver p a.oracle (recap a j).budget worker))
    (level minimum slice : Nat) :
    Closed (OptionStep.route p level minimum slice worker
      (Clock.renew p a minimum slice worker) .resuming) :=
  (renewClosed (a := a) base).resuming p level minimum slice worker

#print axioms Stable.send
#print axioms Closed.configured
#print axioms Closed.install
#print axioms Closed.resuming
#print axioms resumingClosed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
