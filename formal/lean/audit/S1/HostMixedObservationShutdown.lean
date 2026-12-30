import HostMixedObservationReturn

/-! The shutdown branch may consume one answer to close the
    listener or request the current completion count. The scheduler
    can supply any old word to the poll continuation. -/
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

theorem Stable.dropAnswer (h : Stable q)
    (eq : w.data.host.tape = Machine.tail q.data.host.tape) : Stable w := by
  apply h.suffix (n := 1)
  rw [eq]
  funext j
  simp only [Machine.tail,Nat.add_comm 1 j]

theorem Stable.poll (h : Stable q) (p : Schema.Program) (b : Raw.Budget) :
    Kept (.atomic 2 3 (EchoCounter.op .poll (Positive.save p b q))) := by
  have fixed (i : Nat) : node emptyObs ∘ Positive.save p b q i = Positive.save p b q i := by
    funext v
    exact (show Stable (Positive.save p b q i v) from h.same rfl).fixed
  simp only [Kept,Tasks.Transport.action,EchoCounter.op]
  split <;> rw [Tasks.Transport.atomic,fixed]

theorem Stable.shutdown (h : Stable q)
    (ok : Configured.shutdown p b q = some act) : Kept act := by
  cases Configured.stopping ok with
  | close step => exact (h.dropAnswer step.tape).next
  | poll load => rw [load.result]; exact h.poll p b
  | test step => exact (h.same step.kept.tape).next
  | ret _ => rfl

theorem Closed.finishAt (h : Closed m) (p : Schema.Program) (level minimum slice : Nat) :
    Closed (Configured.finishAt p level minimum slice m) := by
  apply closed.mpr
  intro v start
  have rest := closed.mp (h.repeatAt p level minimum slice) v start
  simp only [Configured.finishAt]
  split
  · cases hit : Configured.shutdown p (Configured.time level minimum slice v) v with
    | none => exact rest
    | some step => exact start.shutdown hit
  exact rest

theorem Closed.returning (h : Closed m) (p : Schema.Program) (level minimum slice : Nat)
    (worker : Raw.Budget) : Closed (OptionStep.returning p level minimum slice worker m) :=
  (h.enable p worker).finishAt p level minimum slice

#print axioms Stable.dropAnswer
#print axioms Stable.poll
#print axioms Stable.shutdown
#print axioms Closed.finishAt
#print axioms Closed.returning
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
