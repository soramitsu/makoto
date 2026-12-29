import HostCellRelayRounds
import HostCellWorkerOwners

/-! Relate the worker's actual table after any continuous replay
    to the whole-pool count of references. The cell payloads remain
    in the scheduler. The registry projection counts only handles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Registry
open Schema Raw.Full Raw.Full.Goal SharedHeap.Schedule Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Owners (pair forkedTable baseTable)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat}
    {a u : Table} {w : Start}

theorem references (guarded : Guarded p f k cells w) (name : Nat → Nat) :
    (Owners.view name).stack w = pair name := by
  simp only [Owners.view,Mutex.Lifetime.owners,guarded.held]
  rfl

private theorem size (t : Continuous.Rounds.Turn p b a u) : u.tasks.next = a.tasks.next := by
  obtain ⟨v,live,event⟩ := t.event
  cases event with
  | record proof =>
    obtain ⟨_,_,_,_,_,old,_,_,update,_⟩ := proof.recorded
    obtain ⟨_,_,h,fire⟩ := (proof.unique _).mpr rfl
    cases Option.some.inj (h.symm.trans live)
    have same := (Continuous.unique update proof.checked old _).mp fire
    cases same
    rfl
  | increment _ _ _ after _ _ => rw [after]; rfl
  | returned _ done => rw [done]; rfl

theorem workerOnly (ok : Continuous.Rounds.trace p b n a = some u) :
    u.tasks = a.tasks.put 2 (u.tasks.read 2) := by
  have same : u.tasks.next = a.tasks.next := by
    induction n generalizing a with
    | zero => cases ok; rfl
    | succ n ih =>
      rw [Continuous.Rounds.trace] at ok
      obtain ⟨v,go,rest⟩ := Option.bind_eq_some_iff.mp ok
      exact (ih rest).trans (size (Continuous.Rounds.turn go))
  have other := (Continuous.Rounds.play ok).other
  change Tasks.Table.mk u.tasks.next u.tasks.read = Tasks.Table.mk a.tasks.next _
  rw [same]
  congr 1
  funext i
  by_cases h : i = 2
  · subst i; rfl
  simp only [if_neg h,other i h]

def Account (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (a u : Table) : Prop :=
  (∃ q, u.tasks.read 2 = some (.live 14 q) ∧ Guarded p f k cells q ∧
    Update (Owners.view name) (forkedTable name) a.tasks (forkedTable name) u.tasks ∧
    Aligned (Owners.view name) (forkedTable name) u.tasks ∧
    ∀ id, (Owners.view name).count u.tasks id = (Owners.view name).count a.tasks id) ∨
  (u.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    (∃ q z, Guarded p f k cells q ∧ Continuous.endAt p b q = some z ∧
      WorkerTurn.release f q.aux = some (fun _ => none)) ∧
    SharedHeap.drop (forkedTable name) 2 = some (Owners.afterAtomic name) ∧
    SharedHeap.drop (Owners.afterAtomic name) 1 = some (baseTable name) ∧
    Update (Owners.view name) (forkedTable name) a.tasks (baseTable name) u.tasks ∧
    Aligned (Owners.view name) (baseTable name) u.tasks ∧
    ∀ id, (Owners.view name).count u.tasks id = (pair name).count id)

theorem account (guarded : Guarded p f k cells w) (idx : 2 < a.tasks.next)
    (live : a.tasks.read 2 = some (.live 14 w))
    (aligned : Aligned (Owners.view name) (forkedTable name) a.tasks)
    (ok : Continuous.Rounds.trace p b n a = some u) : Account p f k name b a u := by
  have slots := workerOnly ok
  rcases repeated (.inl ⟨w,live,guarded⟩) ok with ⟨q,read,after⟩|⟨done,exit⟩
  · have change : Update (Owners.view name) (forkedTable name) a.tasks (forkedTable name) u.tasks := by
      rw [slots,read]
      refine Update.edit idx ?_
      rw [live]
      simp only [View.ids,references guarded name,references after name]
      exact SharedHeap.Balance.refl aligned.good _
    have current := (preserve aligned change).1
    exact .inl ⟨q,read,after,change,current,fun i => (current.count i).symm.trans (aligned.count i)⟩
  obtain ⟨atom,mutex,_⟩ := Owners.workerDrops name aligned.good
  refine .inr ⟨done,exit,atom,mutex,?_⟩
  rw [slots,done]
  exact Owners.workerUpdate (pool := a) aligned idx live (references guarded name)

theorem splitAt (guarded : Guarded p f k cells w) (idx : 2 < a.tasks.next)
    (live : a.tasks.read 2 = some (.live 14 w))
    (aligned : Aligned (Owners.view name) (forkedTable name) a.tasks)
    {m : Nat} (ok : Continuous.Rounds.trace p b (m+n) a = some u) :
    ∃ v, Continuous.Rounds.trace p b m a = some v ∧ Continuous.Rounds.trace p b n v = some u ∧
      Account p f k name b a v ∧ (0 < n → Account p f k name b v u) := by
  rw [Continuous.Rounds.append] at ok
  obtain ⟨v,head,tail⟩ := Option.bind_eq_some_iff.mp ok
  have held := account guarded idx live aligned head
  refine ⟨v,head,tail,held,?_⟩
  intro pos
  have next : 2 < v.tasks.next := by rw [workerOnly head]; exact idx
  rcases held with ⟨q,seen,keep,_,book,_⟩|⟨done,_⟩
  · exact account keep next seen book tail
  cases n with
  | zero => omega
  | succ n =>
    rw [Continuous.Rounds.trace,(Continuous.Rounds.finish done).1] at tail
    contradiction

open Nested.After

theorem started {s : Mutex.Chain} {o : Heap.Oracle} {header launch z child : Start}
    {accept final : Post.Config} (h : Scheduled p o s header launch z child)
    (path : Post.validate p z (Post.selected true) = some (accept,final))
    (different : name 1 ≠ name 2) (guarded : Guarded p f k cells w) :
    let r := resultPool (incoming s o launch) z child true
    let left := r.resume 2 14 w
    let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
    ∀ a, a = left ∨ a = right →
      Aligned (Owners.view name) (forkedTable name) a.tasks ∧
      ∀ id, (Owners.view name).count a.tasks id = (pair name).count id * 2 := by
  intro r left right table either
  obtain ⟨copy,_,_,forked⟩ := Owners.selectedOwners h name different true
  have live : r.tasks.read 2 = some (.live 14 child) := (h.selected true).2.2.2.1
  have prior := Owners.childRefs h name
  have refs := references guarded name
  have owners : Aligned (Owners.view name) (forkedTable name) table.tasks := by
    rcases either with rfl|rfl
    · exact Owners.saved (a := r) forked (show 2 < 3 by decide) live prior refs
    let parent := r.resume 1 10 (Choices.held z true accept)
    have current : parent.tasks.read 2 = some (.live 14 child) := live
    exact Owners.saved (a := parent) (Owners.parentOwners h name different path).2
      (show 2 < 3 by decide) current prior refs
  refine ⟨owners,fun id => ?_⟩
  have copied : (forkedTable name).refs.count id = (pair name ++ pair name).count id :=
    copy.grantedRefs.count_eq _
  rw [← owners.count,copied,List.count_append,Nat.mul_two]

private theorem joinPath {m : Mutex.Machine} {a u t : Choices.State}
    (prior : Tasks.Reachable m a u) (steps : Tasks.Reachable m u t) : Tasks.Reachable m a t := by
  induction steps with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem fromBytes {bs : List UInt8} {chain : Mutex.Chain}
    (inspected : Decision.inspect bs = some (p,chain)) (different : name 1 ≠ name 2) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept f body,
      Child.Dispatch p f body z root.budget cells 1 0 child w ∧
      let r := resultPool (incoming chain grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      ∀ table, table = left ∨ table = right →
        Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running table) ∧
        (∀ id, (Owners.view name).count table.tasks id = (pair name).count id * 2) ∧
        ∀ total tape, let start := Continuous.beginWorker total w tape
          let active := table.resume 2 14 start
          Aligned (Owners.view name) (forkedTable name) active.tasks ∧
          ∀ n u, Continuous.Rounds.trace p total n active = some u →
            Continuous.Rounds.Replay p total n active u ∧
            Account p f w.ctrl.saved name total active u ∧
            ∀ m j, m+j = n → ∃ v,
              Continuous.Rounds.trace p total m active = some v ∧
              Continuous.Rounds.trace p total j v = some u ∧
              Account p f w.ctrl.saved name total active v ∧
              (0 < j → Account p f w.ctrl.saved name total v u) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,launch,z,child,_,_,accept,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  have h := Mutex.Accept.scheduled (o := grant) input fn rfl rfl
  obtain ⟨before,f,body,_,w,worker,d,rows⟩ :=
    Choices.exhaustive (o := grant) input fn rfl rfl refused granted
      (Positive.handle p (Complete.action p (PostCount.action p)))
  have live := delivered worker d
  refine ⟨same,launch,z,child,w,accept,f,body,d,?_⟩
  intro r left right table either
  obtain ⟨initial,counts⟩ := started h granted different live table either
  refine ⟨?_,counts,?_⟩
  · rcases either with rfl|rfl
    · exact joinPath before (Choices.reachable rows .childFirst).1
    · exact joinPath before (Choices.reachable rows .together).1
  intro total tape start active
  have keep : Guarded p f w.ctrl.saved cells start :=
    ⟨live.lookup,live.tracking,live.roots,live.held,live.separate⟩
  have idx : 2 < table.tasks.next := by
    rcases either with rfl|rfl <;> exact (show 2 < 3 by decide)
  have read : table.tasks.read 2 = some (.live 14 w) := by rcases either with rfl|rfl <;> rfl
  have current := Owners.saved (a := table) initial idx read
    (references live name) (references keep name)
  have present : active.tasks.read 2 = some (.live 14 start) := rfl
  refine ⟨current,?_⟩
  intro n u ok
  refine ⟨Continuous.Rounds.play ok,account keep idx present current ok,?_⟩
  rintro m j rfl
  exact splitAt (a := active) keep idx present current ok

#print axioms references
#print axioms workerOnly
#print axioms account
#print axioms splitAt
#print axioms started
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Registry
