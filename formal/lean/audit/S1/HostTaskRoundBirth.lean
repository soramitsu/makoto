import HostTaskRoundTally

/-! Every offer of the actual driver targets the decoded worker entry.
    The fresh child receives the socket of the issuing node and both
    shared handles. No dispatch can reap an issued identifier. -/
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

variable {b : Raw.Budget} {o : Heap.Oracle} {act : Mutex.Act} {c : Mutex.Start}

def Born (p : Schema.Program) (q c : Mutex.Start) : Prop :=
  Raw.beginAt Raw.machine p 14 = some c.ctrl ∧ c.ctrl.ticks = 0 ∧
  c.aux 1 = some (.shared (.mutex 1)) ∧ c.aux 2 = some (.shared (.atomic 2)) ∧
  ∃ x, Relay.Entry.Socket.descriptor q = some x ∧ (store c).locals[0]? = some (number x .I64)

def BirthAction (p : Schema.Program) (q : Mutex.Start) : Mutex.Act → Prop
  | .spawn id child _ => id = 14 ∧ Born p q child
  | .join .. => False
  | _ => True

theorem firstBorn (ok : Relay.Entry.Socket.offer p o q = some (w,c)) : Born p q c := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,socket,_,_,_,request,made,_,worker,sent,rfl,rfl⟩ := ok
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read,rfl,rfl⟩ := made
  have tag := (HostSpawn.Decoded.prepared read).workerId
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,ctrl,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  rw [tag] at opened
  refine ⟨opened,?_,rfl,rfl,x,socket,rfl⟩
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at opened
  obtain ⟨_,_,_,_,rfl⟩ := opened
  rfl

theorem ordinaryBirth : BirthAction p q (Relay.Entry.Socket.action p o b q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    unfold Mutex.Accept.Continuous.Rounds.action
    split
    · unfold Mutex.Accept.Continuous.dispatch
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
  · exact ⟨rfl,firstBorn (by assumption)⟩
  trivial

theorem retryBirth (ok : Again.attempt p b q = some act) : BirthAction p q act := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,_,ok⟩ := ok
    cases j with
    | none =>
      obtain ⟨d,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      trivial
    | some =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      trivial
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  trivial

theorem cycleBirth {worker : Raw.Budget} :
    BirthAction p q ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    cases Cycle.turn extra with
    | offer ready => exact ⟨rfl,ready.child⟩
    | finish | counted | granted | denied => trivial
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op =>
        rw [Again.exactStep run stop]
        exact retryBirth run
      | none =>
        rw [Again.retained run,stop]
        trivial
    rw [Again.same stop]
    exact ordinaryBirth

theorem choiceBirth {kind : Tasks.Kind} : BirthAction p q (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split <;> trivial

theorem dispatchBirth : BirthAction p q ((fullDriver p a).dispatch q) := by
  simp only [fullDriver,machine,driver,fallback,tailDriver,Echo.choices,Growth.connected]
  split
  · trivial
  split
  · trivial
  split
  · exact choiceBirth
  split
  · exact choiceBirth
  split
  · trivial
  exact cycleBirth

#print axioms firstBorn
#print axioms ordinaryBirth
#print axioms retryBirth
#print axioms cycleBirth
#print axioms choiceBirth
#print axioms dispatchBirth

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
