import HostHeapRelayEntry

/-! Recover the heap operation and actual answer from each successful
    primitive effect. Clone relates both stores to the very same cell.
    A new allocation exposes the exact pending option, including denial. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Witness (p : Schema.Program) (a : Interface) (o : Heap.Oracle) (s t : State)
    (d i : Nat) (args : List Schema.Arg) (ghosts : List Schema.Spec) :=
  ghosts = [] ∧
  ((∃ arg x store cell, args = [.Value arg] ∧
    readOperand s.data.store arg = some (x,store) ∧
    t.cells = .pending d cell::s.cells ∧
    Receipt p a i o s.data.next (.sharedTryNew x) (.allocated (cell.map (·.value))) t.data.next) ∨
   (∃ src h slots cell rest, args = [.Shared ⟨src,[]⟩] ∧
    SharedHeap.pick src s.cells = some (.active h slots cell,rest) ∧
    t.cells = .active d (h::slots) cell::rest ∧ t.data = s.data ∧
    Receipt p a i o s.data.next (.sharedClone cell.value) (.cloned cell.value) t.data.next))

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s t : State} {d i : Nat} {args : List Schema.Arg} {ghosts : List Schema.Spec}

theorem primitive (ran : effect p f a o s (.Call (some d) (.Fn i) args ghosts) = some t) :
    Witness p a o s t d i args ghosts := by
  unfold effect at ran
  split at ran <;> try contradiction
  all_goals rename_i result; cases result
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
      Bool.and_eq_true] at ran
    obtain ⟨_,⟨⟨linked,_⟩,_⟩,x,store,read,_,_,alloc⟩ := ran
    simp only [allocate,Option.bind_eq_bind,read,Option.bind_some,Option.bind_eq_some_iff] at alloc
    obtain ⟨_,_,alloc⟩ := alloc
    have answer := fun y next (hit : Heap.run o s.data.next (.sharedTryNew x) = some (y,next)) =>
      SharedHeap.contract (op := .sharedTryNew x) linked trivial hit
    refine ⟨rfl,.inl ?_⟩
    cases take : o s.data.next <;> simp only [Heap.run,take,ite_true,Bool.false_eq_true,ite_false] at alloc
    · cases alloc
      refine ⟨_,x,store,_,rfl,read,rfl,?_⟩
      have hit : Heap.run o s.data.next (.sharedTryNew x) =
          some (.allocated none,s.data.next+1) := by simp [Heap.run,take]
      exact ⟨hit,answer _ _ hit⟩
    cases pool : s.data.stock <;> rw [pool] at alloc <;> try contradiction
    cases alloc
    refine ⟨_,x,store,_,rfl,read,rfl,?_⟩
    have hit : Heap.run o s.data.next (.sharedTryNew x) =
        some (.allocated (some x),s.data.next+1) := by simp [Heap.run,take]
    exact ⟨hit,answer _ _ hit⟩
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Bool.and_eq_true] at ran
  obtain ⟨_,⟨⟨linked,_⟩,_⟩,entry,rest,picked,ran⟩ := ran
  cases entry <;> try contradiction
  rename_i h slots cell
  simp only [Option.bind_eq_some_iff] at ran
  obtain ⟨_,_,cloned⟩ := ran
  simp only [SharedHeap.alias,Option.bind_eq_bind,picked,Option.bind_some,Option.bind_eq_some_iff,
    Heap.run,Option.pure_def,Option.some.injEq] at cloned
  obtain ⟨_,_,rfl⟩ := cloned
  refine ⟨rfl,.inr ⟨_,h,slots,cell,rest,rfl,picked,rfl,rfl,?_⟩⟩
  exact ⟨rfl,SharedHeap.contract (op := .sharedClone cell.value) (oracle := o) linked trivial rfl⟩

#print axioms primitive
end Makoto.S1.HostReserve.Shared.Relay
