import HostSpawn

/-! Detach consumes one live task value and all rights to that worker
    held by its owner. The worker remains in the scheduler. The pool
    invariant rules out a second owner in any other suspended stack. -/
namespace Makoto.S1.HostDetach
open SharedCells HostSpawn Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 2000000

def remove (q : Bundle) (j : TaskId) : Bundle :=
  {q with workers := q.workers.filter fun w => w.1 != j}

def consume (q : Snapshot) (i : Nat) : Option (TaskId × Snapshot) := do
  let (.task j,slots) ← operand q.slots (.move i) | none
  if q.grants.workers.any fun w => w.1 == j then
    return (j,⟨slots,remove q.grants j⟩)
  else none

variable {q dest : Snapshot} {i d j : Nat} {t : Tag}

theorem removeIff (x : Ticket) (b : Bundle) (j : Nat) :
    rights (remove b j) x ↔ rights b x ∧ x.key ≠ .worker j := by
  simp only [rights,remove,List.mem_filter,bne_iff_ne]
  constructor
  · rintro (⟨h,mem,rfl⟩ | ⟨w,⟨mem,ne⟩,rfl⟩)
    · exact ⟨.inl ⟨h,mem,rfl⟩,by simp [Handle.ticket,Ticket.key]⟩
    · exact ⟨.inr ⟨w,mem,rfl⟩,by simp [Ticket.key,ne]⟩
  · rintro ⟨(cell | ⟨w,mem,rfl⟩),other⟩
    · exact .inl cell
    · exact .inr ⟨w,⟨mem,fun eq => other (congrArg Key.worker eq)⟩,rfl⟩

theorem specified (ran : consume q d = some (j,dest)) :
    q.slots d = some (.task j) ∧ (∃ tag, permits q (.worker j tag)) ∧
    dest.slots = setSlot q.slots d none ∧
    (∀ x, permits dest x ↔ permits q x ∧ x.key ≠ .worker j) := by
  cases read : operand q.slots (.move d) with
  | none => simp [consume,read] at ran
  | some pair =>
    obtain ⟨v,s⟩ := pair
    cases v <;> simp [consume,read] at ran
    obtain ⟨⟨tag,mem⟩,rfl,rfl⟩ := ran
    simp only [operand,readSlot,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨v,⟨u,live,h⟩,wrote⟩ := read
    split at wrote
    · contradiction
    simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at wrote
    obtain ⟨eqv,rfl⟩ := wrote
    have same : v = u := by
      obtain ⟨_,_,z⟩ := h
      exact (Option.some.inj z).symm
    exact ⟨live.trans (congrArg some (same.symm.trans eqv)),⟨tag,.inr ⟨_,mem,rfl⟩⟩,
      rfl,fun x => removeIff x _ _⟩

theorem once (ran : consume q d = some (j,dest)) :
    consume dest d = none ∧ ∀ tag, ¬permits dest (.worker j tag) := by
  obtain ⟨_,_,slots,left⟩ := specified ran
  constructor
  · simp [consume,slots,operand,readSlot,setSlot]
  · exact fun tag held => ((left _).mp held).2 rfl

theorem released {X : Type} {r : Pool Snapshot X} (good : Good permits r)
    (active : r.tasks.read i = some (.live t q)) (ran : consume q d = some (j,dest)) :
    Good permits (r.resume i t dest) ∧
    (∀ k y, Holds permits (r.resume i t dest) k y → y.key ≠ .worker j) ∧
    (r.resume i t dest).tasks.read j = r.tasks.read j := by
  obtain ⟨_,⟨tag,prior⟩,_,left⟩ := specified ran
  obtain ⟨ok,gone⟩ := good.consume active prior trivial (fun x h => (left x).mp h)
  obtain ⟨rank,strict⟩ := good.order
  have lt := strict i j tag ⟨t,q,active,prior⟩
  have ne : j ≠ i := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
  exact ⟨ok,gone,by simp [Pool.resume,Table.put,ne]⟩

#print axioms specified
#print axioms once
#print axioms released
end Makoto.S1.HostDetach
