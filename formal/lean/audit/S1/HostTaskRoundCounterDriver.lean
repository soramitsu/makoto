import HostTaskRoundSelect

/-! Classify every dispatch of the linked driver, including repeated
    parent refusals and the worker's service continuation. No hypothesis
    about an uninspected program counter is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {b : Raw.Budget} {o : Heap.Oracle} {act : Mutex.Act}

def CounterOp : Mutex.Act → Prop
  | .atomic id ty op => id = 2 ∧ ty = 3 ∧ ∃ k, op = .fetchAddWrap (EchoCounter.word 1) k
  | .intoInner .. => False
  | _ => True

theorem serviceCounter :
    CounterOp (Mutex.Accept.Continuous.Rounds.action p b q) := by
  unfold Mutex.Accept.Continuous.Rounds.action
  split
  · unfold Mutex.Accept.Continuous.dispatch
    split <;> trivial
  · split
    · exact ⟨rfl,rfl,_,rfl⟩
    trivial
  · split <;> trivial
  · trivial

theorem ordinaryCounter : CounterOp (Relay.Entry.Socket.action p o b q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    exact serviceCounter
  split
  · trivial
  split
  · split <;> trivial
  unfold Mutex.Accept.dispatch
  split <;> trivial

theorem retryCounter (ok : Again.attempt p b q = some act) : CounterOp act := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,_,ok⟩ := ok
    cases j with
    | none =>
      obtain ⟨d,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨rfl,rfl,_,rfl⟩
    | some =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      trivial
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  trivial

theorem cycleCounter {worker : Raw.Budget} :
    CounterOp ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    cases Cycle.turn extra <;> first | trivial | exact ⟨rfl,rfl,_,rfl⟩
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op =>
        rw [Again.exactStep run stop]
        exact retryCounter run
      | none =>
        rw [Again.retained run,stop]
        trivial
    rw [Again.same stop]
    exact ordinaryCounter

theorem choiceCounter {kind : Tasks.Kind} : CounterOp (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split <;> trivial

theorem dispatchCounter : CounterOp ((fullDriver p a).dispatch q) := by
  simp only [fullDriver,machine,driver,fallback,tailDriver,Echo.choices,Growth.connected]
  split
  · trivial
  split
  · trivial
  split
  · exact choiceCounter
  split
  · exact choiceCounter
  split
  · trivial
  exact cycleCounter

#print axioms serviceCounter
#print axioms ordinaryCounter
#print axioms retryCounter
#print axioms cycleCounter
#print axioms choiceCounter
#print axioms dispatchCounter

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
