import HostWorkerBirth

/-! The clock guard cannot invent a spawn. All workers emitted
    by a successful dispatch originate at one of the two launch paths. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
variable {a : HostBox.Request emptyObs} {c : Start} {o : Heap.Oracle} {worker : Raw.Budget}
    {f : Option Tasks.TaskId → Start} {act : Mutex.Act}

def Supplies (p : Schema.Program) : Mutex.Act → Prop
  | .spawn _ c _ => Fresh p c
  | _ => True

theorem ordinarySupply : Supplies p (Relay.Entry.Socket.action p o b q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    unfold Rounds.action
    split
    · unfold dispatch
      split <;> trivial
    · split <;> trivial
    · split <;> trivial
    · trivial
  split
  · trivial
  split
  · split <;> trivial
  unfold Mutex.Accept.dispatch
  split
  · exact freshSocket (by assumption)
  trivial

theorem retrySupply (ok : Again.attempt p b q = some act) : Supplies p act := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,_,ok⟩ := ok
    cases j <;> obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok <;> cases eq <;> trivial
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  trivial

theorem cycleSupply : Supplies p ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    cases Cycle.turn extra with
    | offer launched => exact freshLaunch launched
    | finish | granted | denied | counted => trivial
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op => rw [Again.exactStep run stop];exact retrySupply run
      | none => rw [Again.retained run,stop];trivial
    rw [Again.same stop]
    exact ordinarySupply

theorem tailSupply :
    Supplies p ((Dispatch.Rules.Levels.Rounds.workerTail p a b).dispatch q) := by
  have chosen (kind : Tasks.Kind) : Supplies p (Mutex.choose p q kind) := by
    unfold Mutex.choose
    split <;> trivial
  simp only [Dispatch.Rules.Levels.Rounds.workerTail,Echo.choices,Growth.connected]
  split
  · exact chosen _
  split
  · exact chosen _
  split
  · trivial
  simp only [Dispatch.Rules.Levels.Rounds.service]
  split
  · split <;> trivial
  exact cycleSupply

theorem checkedSupply :
    Supplies p ((Clock.checkedMachine p a b).dispatch q) := by
  cases ok : (Clock.checkedMachine p a b).dispatch q <;> try trivial
  simp only [Clock.checkedMachine,Constructor.machine,Constructor.driver,Constructor.fallback] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have offer := Clock.tailOffer (p := p) (a := a) (worker := b) (q := q)
  have valid := tailSupply (p := p) (a := a) (b := b) (q := q)
  rw [(Clock.guardedSpawn offer ok).2.2] at valid
  exact valid

#print axioms ordinarySupply
#print axioms retrySupply
#print axioms cycleSupply
#print axioms tailSupply
#print axioms checkedSupply

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
