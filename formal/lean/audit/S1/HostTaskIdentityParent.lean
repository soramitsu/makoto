import HostTaskIdentityDetach
import HostTaskRoundHold

/-! The actual loop continuations preserve the first slot through
    spawn setup, both conversion paths, payment and the return edge. -/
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
variable {choice : Post.Task} {xs : List Nat}

theorem slotOffered (ok : Relay.Entry.Socket.offer p o q = some (w,c)) :
    w.aux = q.aux := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,made,_,_,_,rfl,rfl⟩ := ok
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,_,path,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := made
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at path
  obtain ⟨_,route,_,_,_,_,rfl⟩ := path
  exact (visited route).2.2

theorem slotConverted (ok : Relay.Entry.Socket.convert p q = some w) : w.aux 1 = q.aux 1 := by
  simp only [Relay.Entry.Socket.convert,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have part : ∃ j, Post.initialPart p j q = some w := by
    split at ok
    · exact ⟨none,ok⟩
    · exact ⟨some 2,ok⟩
    contradiction
  obtain ⟨j,ran⟩ := part
  simp only [Post.initialPart,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,_,_,_,frame,rfl⟩ := ran
  exact slotFirst frame

theorem slotReleased (ok : Again.release p q = some (choice,w)) : w.aux 1 = q.aux 1 := by
  simp only [Again.release,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,part,_,_,rfl,rfl⟩ := ok
  simp only [Post.extraPart,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq] at part
  obtain ⟨_,_,_,_,_,_,frame,_,_,rfl⟩ := part
  exact slotSecond frame

theorem slotReturned (path : Again.Returns p b q xs w) : w.aux = q.aux := by
  induction path with
  | atEnd => rfl
  | step _ move _ ih => exact ih.trans (Again.moved move).same

theorem slotLoop (ok : Again.nextCopy p b q = some w) : w.aux = q.aux := by
  obtain ⟨_,_,path⟩ := Again.nextIff.mp ok
  exact slotReturned path

theorem MutexSlot.kept (h : MutexSlot q) (same : w.aux 1 = q.aux 1) : MutexSlot w :=
  fun _ read => h _ (same.symm.trans read)

theorem MutexSlot.back (h : MutexSlot q) (j : Option Nat) : MutexSlot (Mutex.Accept.back q j) :=
  h.kept rfl

theorem MutexSlot.child (h : Born p q c) : MutexSlot c := by
  intro id read
  rw [h.2.2.1] at read
  cases read
  rfl

def PreservesSlot : Mutex.Act → Prop
  | .next w => MutexSlot w
  | .withLock _ _ call => ∀ v, MutexSlot (call.resume v)
  | .atomic _ _ (.fetchAddWrap _ k) => ∀ v, MutexSlot (k v)
  | .spawn _ c k => MutexSlot c ∧ ∀ j, MutexSlot (k j)
  | .newCell _ k => ∀ id, MutexSlot (k id)
  | .ret _ | .fault _ => True
  | _ => False

theorem MutexSlot.retry (h : MutexSlot q) (ok : Again.attempt p b q = some act) :
    PreservesSlot act := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,ready,ok⟩ := ok
    have prior : MutexSlot u := h.kept (slotReleased ready)
    cases j with
    | none =>
      obtain ⟨d,add,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      have atAdd := prior.kept (w := d.here) (by rw [(Again.due add).closed.same])
      exact fun _ => atAdd
    | some =>
      obtain ⟨_,loop,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact prior.kept (by rw [slotLoop loop])
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,loop,rfl⟩ := ok
  exact h.kept (by rw [slotLoop loop])

theorem MutexSlot.turn (h : MutexSlot q) (ok : Cycle.Turn p b q act) : PreservesSlot act := by
  cases ok with
  | offer ready =>
    refine ⟨MutexSlot.child ready.child,fun j => ?_⟩
    exact (h.kept (by rw [ready.unchanged.2])).back j
  | finish done =>
    obtain ⟨_,ran,_,same⟩ := done.run
    exact h.kept (by rw [same];exact slotDetach ran)
  | granted _ _ loop | counted _ _ loop => exact h.kept (by rw [slotLoop loop])
  | denied _ _ charge =>
    have atAdd := h.kept (w := _) (by rw [charge.closed.same])
    exact fun _ => atAdd

#print axioms slotOffered
#print axioms slotConverted
#print axioms slotReleased
#print axioms slotLoop
#print axioms MutexSlot.retry
#print axioms MutexSlot.turn

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
