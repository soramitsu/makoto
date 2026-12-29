import HostTaskRoundSlot

/-! A worker can be selected at the child call, lock, increment or
    return. Each successful continuing action preserves a shared mutex
    in slot one. In particular this path cannot reach a spawn. -/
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

variable {b : Raw.Budget} {o : Heap.Oracle} {kind : Tasks.Kind}
open Mutex.Accept.Continuous (inspect counter)

def Holds : Mutex.Act → Prop
  | .newCell _ k => ∀ id, OwnsMutex (k id)
  | .next w => OwnsMutex w
  | .withLock _ _ call => ∀ v, OwnsMutex (call.resume v)
  | .atomic _ _ (.fetchAddWrap _ k) => ∀ v, OwnsMutex (k v)
  | .ret _ | .fault .invalid => True
  | _ => False

theorem heldCall (ok : Child.enter p b q = some w) : OwnsMutex w := by
  unfold Child.enter at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨stmt,after⟩,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i id _
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨id,rfl⟩

theorem heldEntry (ok : Relay.Entry.Socket.enter p q = some w) : OwnsMutex w := by
  unfold Relay.Entry.Socket.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,ran,_,_,rfl⟩ := ok
  exact heldCall ran

theorem counterSlot {n : Nat} {d : Mutex.Accept.Continuous.Counter}
    (ok : counter p b n q = some d) : d.before.aux = q.aux := by
  simp only [counter,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rfl

theorem OwnsMutex.service (held : OwnsMutex q) :
    Holds (Mutex.Accept.Continuous.Rounds.action p b q) := by
  obtain ⟨id,h⟩ := held
  unfold Mutex.Accept.Continuous.Rounds.action
  split
  · unfold Mutex.Accept.Continuous.dispatch
    split
    · rename_i d arrived
      exact fun _ => ⟨id,by change d.node.aux 1 = _; rw [(Mutex.Accept.Continuous.reached arrived).held,h]⟩
    trivial
  · split
    · rename_i d arrived
      exact fun _ => ⟨id,by change d.before.aux 1 = _; rw [counterSlot arrived,h]⟩
    trivial
  · split <;> trivial
  trivial

theorem OwnsMutex.cycle (held : OwnsMutex q) {worker : Raw.Budget} :
    Holds ((Cycle.driver p o b worker).dispatch q) := by
  obtain ⟨id,h⟩ := held
  have extra : Cycle.extra p b q = none := by simp [Cycle.extra,h,guard]
  have ordinary : Holds (Relay.Entry.Socket.action p o worker q) := by
    unfold Relay.Entry.Socket.action
    simp only [h,Option.isSome_some,if_true]
    split
    · split
      · exact heldEntry (by assumption)
      trivial
    exact OwnsMutex.service ⟨id,h⟩
  have ne : Relay.Entry.Socket.action p o worker q ≠ .fault .limit := by
    intro eq
    rw [eq] at ordinary
    contradiction
  rw [Cycle.still extra,Again.same ne]
  exact ordinary

theorem OwnsMutex.choose (held : OwnsMutex q) : Holds (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split
  · rename_i w ok
    obtain ⟨id,h⟩ := held
    exact ⟨id,(sameSlot ok).trans h⟩
  · trivial
  trivial

theorem OwnsMutex.dispatch (held : OwnsMutex q) : Holds ((fullDriver p a).dispatch q) := by
  simp only [fullDriver,machine,driver,fallback,tailDriver,Echo.choices,Growth.connected]
  split
  · exact held.made (by assumption)
  split
  · exact held.wrapped (by assumption)
  split
  · exact held.choose
  split
  · exact held.choose
  split
  · rename_i u hit
    obtain ⟨id,h⟩ := held
    exact ⟨id,by rw [admissionSlot hit,h]⟩
  exact held.cycle

#print axioms heldCall
#print axioms heldEntry
#print axioms counterSlot
#print axioms OwnsMutex.service
#print axioms OwnsMutex.cycle
#print axioms OwnsMutex.choose
#print axioms OwnsMutex.dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
