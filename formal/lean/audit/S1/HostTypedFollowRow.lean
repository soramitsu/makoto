import HostTypedFollowMove

/-! Fault exclusion has local content. A live worker must be able to
    enter a checked frame or expose an actual typed path at its next
    selection, regardless of whether the schedule ever selects it. -/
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

def Worker (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (q : Mutex.Start) :=
  Clean p q ∧ Pair q ∧
    ((Duration.Fresh p q ∧ ∃ w, m.dispatch q = .next w ∧ Entered p q w ∧ Duration.InWorker w) ∨
      (Duration.InWorker q ∧ ExactPair q ∧ Inspected p b q ∧ Observed p b q ∧ Prefixes p b q))

def Row (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) : Slot → Prop
  | none => True
  | some (.done tag y) => tag = 14 ∧ y = Raw.Full.unit
  | some (.live tag q) => tag = 14 ∧ Worker p b m q

def Available (m : Mutex.Machine) (r : Mutex.Table) :=
  ∀ i tag w, r.tasks.read i = some (.live tag w) → m.dispatch w ≠ .fault .invalid

theorem start (rules : Rules p worker m) (available : Available m t)
    (fresh : Duration.Fresh p q) (pair : Pair q)
    (slot : t.tasks.read i = some (.live 14 q)) : Row p worker m (t.tasks.read i) := by
  obtain ⟨w,go,call,state⟩ := rules.first q fresh pair (available _ _ _ slot)
  rw [slot]
  exact ⟨rfl,call.initial,pair,.inl ⟨fresh,w,go,call,state⟩⟩

theorem resumed (rules : Rules p worker m) (available : Available m t)
    (next : Moved p (t.tasks.read i)) : Row p worker m (t.tasks.read i) := by
  rcases next with done|⟨w,slot,state,pair,free⟩
  · rw [done]
    exact ⟨rfl,rfl⟩
  have live := available _ _ _ slot
  rw [rules.later w state] at live
  have run := inspected live
  have ready := run.observed
  have clean := free ready.2
  rw [slot]
  exact ⟨rfl,⟨ready.2,clean⟩,pair.1,.inr ⟨state,pair,run,ready,prefixes ready clean⟩⟩

theorem advanced (rules : Rules p worker m) (actor : Worker p worker m q)
    (fire : Tasks.Fire m r i 14 (m.dispatch q) (.running t)) :
    Moved p (t.tasks.read i) := by
  rcases actor with ⟨clean,_,⟨_,w,go,enter,state⟩|⟨state,pair,_,ready,_⟩⟩
  · rw [go] at fire
    cases fire
    exact .inr ⟨w,by simp [Tasks.Pool.resume,Tasks.Table.put],state,
      ⟨enter.handles,enter.apart⟩,fun _ => enter.worker.2⟩
  rw [rules.later q state] at fire
  rcases Signal.checked p worker (Continuous.Rounds.model p worker) q with same | ⟨_,done,_⟩
  · change Signal.action p worker q (Continuous.Rounds.action p worker q) =
        Continuous.Rounds.action p worker q at same
    rw [same] at fire
    exact resume rules.code state pair clean.2 ready fire
  change Signal.action p worker q (Continuous.Rounds.action p worker q) = .ret Raw.Full.unit at done
  rw [done] at fire
  exact retiring fire

#print axioms start
#print axioms resumed
#print axioms advanced
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
