import HostTaskIdentityParent

/-! Neither dispatcher can introduce a different shared mutex into
    the live lock slot. The service may use an independent budget. -/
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

variable {worker b : Raw.Budget} {o : Heap.Oracle} {act : Mutex.Act}
    {id : Nat} {c : Mutex.Start} {bs : List UInt8}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

open Mutex.Accept

theorem MutexSlot.socket (h : MutexSlot q) (ok : Relay.Entry.Socket.enter p q = some w) :
    MutexSlot w := by
  unfold Relay.Entry.Socket.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,ran,_,_,rfl⟩ := ok
  exact h.enter ran

theorem MutexSlot.round (h : MutexSlot q) :
    PreservesSlot (Continuous.Rounds.action p worker q) := by
  unfold Continuous.Rounds.action
  split
  · unfold Continuous.dispatch
    split
    · rename_i d arrived
      have stored := h.kept (w := d.node) (by rw [(Continuous.reached arrived).held])
      exact fun _ => stored
    trivial
  · split
    · rename_i d arrived
      have stored := h.kept (w := d.before) (by rw [counterSlot arrived])
      exact fun _ => stored
    trivial
  · split <;> trivial
  trivial

theorem MutexSlot.ordinary (h : MutexSlot q) :
    PreservesSlot (Relay.Entry.Socket.action p o worker q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split
      · exact h.socket (by assumption)
      trivial
    exact h.round
  split
  · trivial
  split
  · split
    · exact h.kept (slotConverted (by assumption))
    trivial
  unfold Mutex.Accept.dispatch
  split
  · rename_i z child offer
    have first : MutexSlot z := h.kept (by rw [slotOffered offer])
    exact ⟨MutexSlot.child (firstBorn offer),first.back⟩
  trivial

theorem MutexSlot.cycle (h : MutexSlot q) :
    PreservesSlot ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    exact h.turn (Cycle.turn extra)
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op =>
        rw [Again.exactStep run stop]
        exact h.retry run
      | none =>
        rw [Again.retained run,stop]
        trivial
    rw [Again.same stop]
    exact h.ordinary

theorem MutexSlot.newCell (h : MutexSlot q) (d : Request) (index : Nat) :
    MutexSlot (registered p b q d index) := by
  intro mu read
  by_cases same : 1 = d.atSite.dst
  · cases kind : d.cell.kind <;>
      simp [registered,setSlot,same,SharedCells.raw,ticket,kind] at read
  exact h mu (by simpa [registered,setSlot,same] using read)

theorem MutexSlot.published (h : MutexSlot q) (x : Wrap) :
    MutexSlot (result p b q x o) := by
  intro mu read
  by_cases dst : 1 = x.site.dst
  · simp [result,CellStep.published,setSlot,dst] at read
  by_cases src : 1 = x.src
  · simp [result,CellStep.published,setSlot,src] at read
  exact h mu (by simpa [result,CellStep.published,setSlot,dst,src] using read)

theorem MutexSlot.choice {kind : Tasks.Kind} (h : MutexSlot q) :
    PreservesSlot (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split
  · exact h.kept (sameSlot (by assumption))
  · trivial
  trivial

theorem MutexSlot.through (h : MutexSlot q) (rest : PreservesSlot (m.dispatch q)) :
    PreservesSlot ((machine p b o (Echo.choices p (Growth.connected p m))).dispatch q) := by
  simp only [machine,driver,fallback,Echo.choices,Growth.connected]
  split
  · exact h.newCell _
  split
  · exact h.published _
  split
  · exact h.choice
  split
  · exact h.choice
  split
  · rename_i u hit
    exact h.kept (by rw [admissionSlot hit])
  exact rest

theorem MutexSlot.full (h : MutexSlot q) : PreservesSlot ((fullDriver p a).dispatch q) :=
  h.through h.cycle

theorem MutexSlot.scheduled (h : MutexSlot q) :
    PreservesSlot ((Rounds.scheduled p a worker).dispatch q) := by
  apply h.through
  simp only [service]
  split
  · split
    · rename_i ok
      have input : MutexSlot (Continuous.beginWorker worker q q.data.host.tape) := h
      exact input.enter (provisioned ok).2
    trivial
  exact h.cycle

#print axioms MutexSlot.ordinary
#print axioms MutexSlot.cycle
#print axioms MutexSlot.through
#print axioms MutexSlot.full
#print axioms MutexSlot.scheduled

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
