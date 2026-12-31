import HostPayloadCorrect
import HostCellRetireExit

/-! At a denied constructor, Tasks still shows the entry's published
    cell. Its return has no successor pool. Apply the actual drop
    projection to that same pool to check empty slots after cleanup. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime.Retire
open Raw.Full SharedHeap.Schedule.Payload
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {r : Table}
  {q dest : Start} {k : Tasks.Kind} {name : Nat → Nat} {ids : List Nat}

def Final (p : Schema.Program) (name : Nat → Nat) (r : Table) (ids : List Nat) :=
  ¬ Inventory.Empty r ∧
    ∃ x, finish p name r = some x ∧ x.before.refs = ids ∧ x.after.books.Perm x.before.books ∧
      x.after.data.store.retired = ids ∧ x.cells.next = r.cells.next ∧
      Inventory.Empty {r with cells := x.cells} ∧ Inventory.vacant {r with cells := x.cells} = true

theorem settled (done : Cleared p s o name r q dest k ids) : Final p name r ids := by
  constructor
  · intro free
    have h := free.2 1
    rw [done.terminal.resident] at h
    contradiction
  obtain ⟨x,seen,_,_,before,_,_,paid,books,_,next,none,_⟩ := done.cleanup
  refine ⟨x,seen,before,books,paid,next,⟨done.alone,none⟩,?_⟩
  simp only [Inventory.vacant,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none]
  exact ⟨fun i _ => if h : i = 1 then .inl h else .inr (done.alone i h),fun i _ => none i⟩

theorem slots {bs : List UInt8} (dec : Raw.decodeAll bs = some p) (ok : Mutex.join p = some s)
    (stop : (o 0 && o 1) = false) (name : Nat → Nat) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    let a := if o 0 then s.post o else s.first.pool o
    (∀ rest, Tasks.Reachable (combined p o rest) (.running s.firstPool) (.running a)) ∧
    (∀ rest, Tasks.Step (combined p o rest) (.running a) (.exit (number 2 .U8))) ∧
    Final p name a (if o 0 then [name 1] else []) := by
  have c := checked ok o stop name
  exact ⟨Raw.uniqueAt dec,c.terminal.reachable,c.terminal.exit,settled c⟩

#print axioms settled
#print axioms slots
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime.Retire
