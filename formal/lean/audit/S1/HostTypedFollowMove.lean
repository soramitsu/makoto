import HostTypedFollowDriver

/-! Every successful worker selection either leaves exactly the delivered
    handles on a checked continuation or consumes them at unit retirement.
    The destination's shape is recovered from its next dispatch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

def ExactPair (q : Mutex.Start) :=
  Pair q ∧ ∀ k, k ≠ 1 → k ≠ 2 → q.aux k = none

theorem ExactPair.same (held : ExactPair q) (eq : v.aux = q.aux) : ExactPair v := by
  unfold ExactPair Pair
  rw [eq]
  exact held

abbrev Slot := Option (Tasks.Thread Mutex.Start Raw.Full.Value)

def Moved (p : Schema.Program) (slot : Slot) :=
  slot = some (.done 14 Raw.Full.unit) ∨
  ∃ w, slot = some (.live 14 w) ∧ Duration.InWorker w ∧ ExactPair w ∧
    (Calls.shape p w.data.host.calls = true → Clear w)

theorem lock {d : Continuous.Lock} (ok : Continuous.inspect p worker n q = some d)
    (state : Duration.InWorker q) (pair : ExactPair q) (good : Prefixes p worker q)
    (fire : Tasks.Fire m r i 14 (.withLock d.request.id 2 (Continuous.call p worker d))
      (.running t)) : Moved p (t.tasks.read i) := by
  have facts := Continuous.reached ok
  obtain ⟨_,_,path⟩ := facts.path
  cases fire with
  | @withLock _ _ _ _ _ _ result _ _ =>
    let ticks := (Calls.word result).getD 0
    refine .inr ⟨Continuous.back d ticks,?_,Duration.lockResume state ok ticks,
      pair.same facts.held,fun _ => (good _ _ _ _ path.live).2.1⟩
    simp only [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,if_true]
    rfl

theorem atomic {d : Continuous.Counter} (ok : Continuous.counter p worker n q = some d)
    (code : Duration.layout p = true) (state : Duration.InWorker q) (pair : ExactPair q)
    (free : Clear q) (ready : Observed p worker q)
    (fire : Tasks.Fire m r i 14 (.atomic 2 3 (EchoCounter.op .service d.k)) (.running t)) :
    Moved p (t.tasks.read i) := by
  cases fire with
  | @atomic _ _ _ old _ =>
    refine .inr ⟨d.k 35 old,?_,Duration.counterResume code state ok old,
      pair.same (Duration.beforeCounter ok).2,updated free ready ok⟩
    simp only [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,if_true]
    rfl

theorem retiring (fire : Tasks.Fire m r i 14 (.ret Raw.Full.unit) (.running t)) :
    Moved p (t.tasks.read i) := by
  cases fire
  exact .inl (by simp [Tasks.Table.put])

theorem resume (code : Duration.layout p = true) (state : Duration.InWorker q)
    (pair : ExactPair q) (free : Clear q) (ready : Observed p worker q)
    (fire : Tasks.Fire m r i 14 (Continuous.Rounds.action p worker q) (.running t)) :
    Moved p (t.tasks.read i) := by
  unfold Continuous.Rounds.action at fire
  split at fire
  · unfold Continuous.dispatch at fire
    split at fire
    · exact lock (by assumption) state pair (prefixes ready free) fire
    cases fire
  · split at fire
    · exact atomic (by assumption) code state pair free ready fire
    cases fire
  · split at fire
    · exact retiring fire
    cases fire
  cases fire

#print axioms ExactPair.same
#print axioms lock
#print axioms atomic
#print axioms retiring
#print axioms resume
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
