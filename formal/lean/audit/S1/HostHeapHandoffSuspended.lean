import HostHeapHandoffState

/-! Inside a callee, the original local declarations check the
    operands. Suspended aliases live beyond those declarations and
    do not change during the callee's alias operations. -/
namespace Makoto.S1.HostReserve.Shared.Handoff
open Schema Raw Full Raw.Full.SharedHeap Alias
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


def user : StmtKind → Option (Nat × Nat)
  | .Call none (.Fn i) [.Value (.Move j)] [] => some (i,j)
  | _ => none

variable {p : Schema.Program} {f g : Func} {a : Interface} {o : Heap.Oracle}
    {slots more saved ids : List Nat} {n : Nat} {cell : Cell} {op : StmtKind}

theorem intrinsic (ok : nextSlots p g a slots op = some more) : user op = none := by
  unfold nextSlots at ok
  split at ok <;> first | rfl | contradiction

private theorem vacancy {j d : Nat} (off : d ∉ j::slots) (small : d < g.locals.length) :
    SharedHeap.free (inside f g cell n ids saved (j::slots)).mem d = true := by
  have free : d ∉ parked g saved := fun h => (Nat.not_le_of_lt small) (offset h)
  have room : d < (layout f (some g)).locals.length := by
    simp [layout]; omega
  simp [SharedHeap.free,inside,Alias.view.1,Alias.view.2.2.2.2,blank,room,free,
    Full.empty,Value.kind,Value.children]
  simpa using off

private theorem hit {j i : Nat} (on : i ∈ j::slots) :
    SharedHeap.pick i (inside f g cell n ids saved (j::slots)).mem.cells =
      some (.active j (slots ++ parked g saved) cell,[]) := by
  rcases List.mem_cons.mp on with rfl|mem
  · simp [inside,handles,SharedHeap.pick,Entry.roots]
  · simp [inside,handles,SharedHeap.pick,Entry.roots,mem]

theorem suspended (ok : nextSlots p g a slots op = some more)
    (fit : fits p false 64 a.ty cell.value = true) :
    effect p g a o (inside f g cell n ids saved slots).mem op =
      some (inside f g cell n ids saved more).mem ∧
    (inside f g cell n ids saved slots).mem.data.store.retired = [] := by
  have nonempty : slots ≠ [] := by
    rintro rfl
    unfold nextSlots at ok
    split at ok <;> simp [Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨j,js,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  refine ⟨?_,rfl⟩
  unfold nextSlots at ok
  split at ok <;> try contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Bool.and_eq_true,Option.some.injEq] at ok
    obtain ⟨_,_,_,⟨_,linked⟩,_,⟨on,off,short⟩,_,⟨src,dst⟩,rfl⟩ := ok
    simp [effect,linked,src,dst,hit on,fit,alias,vacancy off short,guard,Heap.run]
    rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Bool.and_eq_true,Option.some.injEq] at ok
    obtain ⟨_,⟨on,off,short⟩,_,⟨src,dst⟩,rfl⟩ := ok
    simp [effect,src,dst,hit on,move,vacancy off short,guard]
    simp only [inside,List.cons_append,handles]
    rw [← List.cons_append,List.erase_append_left _ on]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,⟨on,src⟩,rfl⟩ := ok
    rename_i k _
    simp [effect,src,drop,hit on,remove,SharedHeap.rest,guard]
    rw [← List.cons_append,List.erase_append_left _ on]
    simp only [inside,List.cons_append,handles]
    cases (j::js).erase k ++ parked g saved with
    | nil => simp [Alias.ended,retire,blank,Entry.ids]
    | cons => rfl

#print axioms intrinsic
#print axioms suspended
end Makoto.S1.HostReserve.Shared.Handoff
