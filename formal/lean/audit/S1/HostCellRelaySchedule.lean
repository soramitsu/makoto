import HostCellRelayBounds

/-! Reach the two actual granted orders from inspected bytes.
    After the tape and worker budget are chosen, the parent option
    conversion may occur at any worker boundary. A successful trace
    through completion then bounds all schedules in both orders. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Owners (forkedTable)
open Nested.After
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {m n : Nat} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a u v : Table} {q t : Start}

structure Prepared (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (name : Nat → Nat) (b : Raw.Budget) (q t : Start) (a v : Table) : Prop where
  change : Change p b name q t
  index : 2 < a.tasks.next
  parent : a.tasks.read 1 = some (.live 10 q)
  worker : ∃ w, a.tasks.read 2 = some (.live 14 w) ∧ Guarded p f k cells w
  vacant : ∀ i, i ≠ 1 → i ≠ 2 → a.tasks.read i = none
  initial : Aligned (Owners.view name) (forkedTable name) a.tasks
  other : v = a.resume 1 10 t

theorem Prepared.insertAt (h : Prepared p f k name b q t a v)
    (ok : Continuous.Rounds.trace p b (m+n) a = some u) :
    Continuous.Rounds.trace p b (m+n) v = some (u.resume 1 10 t) ∧
    ∃ r, Insertion p f k name b t m n a r u ∧
      (∀ out, order (mixed p b) m n a out ↔ out = .running (u.resume 1 10 t)) ∧
      Tasks.Reachable (mixed p b) (.running a) (.running (u.resume 1 10 t)) := by
  obtain ⟨w,live,ready⟩ := h.worker
  obtain ⟨r,s⟩ := insert h.change h.parent ready h.index live h.initial ok
  refine ⟨?_,r,s,s.exactOrder⟩
  rw [h.other,commute p b _ a (by decide : 1 ≠ 2),ok]; rfl

theorem Prepared.bounds (h : Prepared p f k name b q t a v)
    (ok : Continuous.Rounds.trace p b n a = some u)
    (done : u.tasks.read 2 = some (.done 14 Raw.Full.unit)) :
    Pending p f k name b q t (n+2) a ∧ Pending p f k name b q t (n+1) v := by
  obtain ⟨w,live,ready⟩ := h.worker
  have owners : Aligned (Owners.view name) (book name a) a.tasks := by
    rw [book,live]
    exact h.initial
  have idx : 1 < a.tasks.next := Nat.lt_trans (by decide : 1 < 2) h.index
  obtain ⟨_,kept,_⟩ := retained h.change idx h.parent owners
  rw [h.other]
  refine ⟨⟨h.change,owners,h.index,h.vacant,.inl ⟨w,live,ready⟩,n,u,ok,done,.inl ⟨h.parent,rfl⟩⟩,
    h.change,kept,h.index,?_,.inl ⟨w,live,ready⟩,n,u.resume 1 10 t,?_,done,.inr ⟨rfl,rfl⟩⟩
  · intro i left right
    simp [Tasks.Pool.resume,Tasks.Table.put,left,h.vacant i left right]
  rw [commute p b _ a (by decide : 1 ≠ 2),ok]; rfl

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
      let q := Mutex.Accept.back z (some 2)
      let t := Choices.held z true accept
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 t).resume 2 14 w
      Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running left) ∧
      Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running right) ∧
      ∀ total tape, let start := Continuous.beginWorker total w tape
        Prepared p f w.ctrl.saved name total q t
          (left.resume 2 14 start) (right.resume 2 14 start) := by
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
  intro r q t left right
  refine ⟨joinPath before (Choices.reachable rows .childFirst).1,
    joinPath before (Choices.reachable rows .together).1,?_⟩
  intro total tape start
  have keep : Guarded p f w.ctrl.saved cells start :=
    ⟨live.lookup,live.tracking,live.roots,live.held,live.separate⟩
  have pair : Choices.Pair r q child := Choices.incomingOnly.fork rfl z child
  have both := (pair.right w).right start
  have initial := (Registry.started h granted different live left (.inl rfl)).1
  have current := Owners.saved (a := left) initial (show 2 < 3 by decide)
    (show left.tasks.read 2 = some (.live 14 w) by rfl)
    (Registry.references live name) (Registry.references keep name)
  refine ⟨change h granted total name,(show 2 < 3 by decide),both.parent,
    ⟨start,both.worker,keep⟩,both.vacant,current,?_⟩
  unfold right left
  rw [exchange,exchange]

#print axioms Prepared.insertAt
#print axioms Prepared.bounds
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
