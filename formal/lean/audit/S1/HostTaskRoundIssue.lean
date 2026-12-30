import HostTaskRoundLocal

/-! Read the clock from the parent and the fresh index from the
    pool. Require agreement before and after each decoded launch.
    The scheduler controls issuance, including on denials. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

def synchronized (r : Mutex.Table) (s : Stamp) : Bool :=
  match r.tasks.read 1 with
  | some (.live 10 q) => decide (Cycle.atCopy q = some s ∧ r.tasks.next = s.fresh)
  | _ => false

theorem agrees (ok : synchronized r s = true) :
    s.valid ∧ r.tasks.next = s.fresh ∧ ∃ q, r.tasks.read 1 = some (.live 10 q) ∧
      Cycle.atCopy q = some s ∧ q.ctrl.ticks = s.ticks ∧
      q.data.host.world.history.length = s.history := by
  unfold synchronized at ok
  split at ok <;> try contradiction
  rename_i q live
  obtain ⟨atQ,cursor⟩ := of_decide_eq_true ok
  have proof := atQ
  simp only [Cycle.atCopy,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at proof
  obtain ⟨_,timed,_,_,rfl⟩ := proof
  obtain ⟨valid,_,_,ticks,history⟩ := Cycle.clocked timed
  exact ⟨valid,cursor,q,live,atQ,ticks,history⟩

def round (m : Mutex.Machine) (r : Mutex.Table) (s : Stamp)
    (yes : Bool) (misses : Nat) : Option Mutex.Table := do
  guard (synchronized r s)
  let some (.live 10 q) := r.tasks.read 1 | none
  let .spawn 14 c k := m.dispatch q | none
  let t ← settle m (fork r 1 10 14 c k yes) yes
  guard (synchronized t (s.next yes misses))
  return t

structure Issued (m : Mutex.Machine) (r t : Mutex.Table) (s : Stamp)
    (yes : Bool) (misses : Nat) : Prop where
  start : synchronized r s = true
  next : synchronized t (s.next yes misses) = true
  steps : Tasks.Reachable m (.running r) (.running t)
  cursor : t.tasks.next = if yes then r.tasks.next + 1 else r.tasks.next
  worker : ∃ c, t.tasks.read r.tasks.next =
    if yes then some (.live 14 c) else r.tasks.read r.tasks.next
  kept : ∀ i, i ≠ 1 → i ≠ r.tasks.next → t.tasks.read i = r.tasks.read i
  cells : ∀ i, i ≠ 2 → t.cells.read i = r.cells.read i

theorem issued (ok : round m r s yes misses = some t) : Issued m r t s yes misses := by
  unfold round at ok
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  have sync := (Calls.guarded.mp pass)
  split at ok <;> try contradiction
  rename_i q live
  split at ok <;> try contradiction
  rename_i c k dispatch
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,done,_,next,rfl⟩ := ok
  have rest := settled done
  have first : Tasks.Step m (.running r) (.running (fork r 1 10 14 c k yes)) := by
    apply Tasks.Step.schedule live
    rw [dispatch]
    cases yes
    · exact .spawnNo
    · exact .spawnYes
  have fresh : 1 < r.tasks.next := by
    rw [(agrees sync).2.1,Stamp.fresh]
    omega
  refine ⟨sync,next,Growth.append (.step .refl first) rest.path,?_,⟨c,?_⟩,?_,?_⟩
  · rw [rest.cursor]
    cases yes <;> rfl
  · rw [rest.workers _ (Nat.ne_of_gt fresh)]
    cases yes <;> simp [fork,Tasks.Table.push,Tasks.Pool.resume,Tasks.Table.put,Nat.ne_of_gt fresh]
  · intro i ne atOld
    rw [rest.workers i ne]
    cases yes <;> simp [fork,Tasks.Table.push,Tasks.Pool.resume,Tasks.Table.put,ne,atOld]
  · intro i ne
    rw [rest.cells i ne]
    cases yes <;> rfl


#print axioms agrees
#print axioms issued
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
