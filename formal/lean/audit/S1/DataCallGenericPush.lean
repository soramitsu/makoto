import DataCallClauses

/-! Test the capacity of the vector in the caller's store. The vector
    value's logical image forgets capacity, so use the actual result of
    VecCapacity and the machine's unsigned comparison before lending. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

namespace Push

def room (s : Store) (q : Place) : Option Bool := do
  let v ← Full.view s q false
  let (_,_,cap) ← operate .VecCapacity [v]
  let .ok (.node (.bit b) []) := binary .Lt (number v.children.length .Usize) cap | none
  return b

variable {s : Store} {q : Place} {o : Operand} {v : Value} {cap : Nat} {xs : List Value}
  {id : Option Nat} {p : Program} {f g : Func} {t : Ty} {spelling : String}

theorem capacity (found : Full.view s q false = some (.node (.vec id cap) xs)) :
    room s q = some (decide (xs.length < cap)) := by
  simp [room,found,operate,Value.children,binary,number,ordered,require,shifts,
    Bind.bind,Except.bind,pure,Except.pure,bit]

theorem reserved (ok : room s q = some true) :
    ∃ id cap xs, Full.view s q false = some (.node (.vec id cap) xs) ∧ xs.length < cap := by
  cases found : Full.view s q false with
  | none => simp [room,found] at ok
  | some v =>
    obtain ⟨k,xs⟩ := v
    cases k <;> try simp [room,found,operate] at ok
    refine ⟨_,_,_,rfl,?_⟩
    simpa [Value.children,binary,number,ordered,require,shifts,Bind.bind,Except.bind,
      pure,Except.pure,bit] using ok

theorem taken {m : Store} (ok : Full.take s q false = some (v,m)) :
    Full.view s q false = some v := by
  simp only [Full.take] at ok
  simp only [Full.view]
  split at ok
  · rename_i yes
    rw [if_pos yes]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨w,atW,_,live,_,_,_,_,rfl,_⟩ := ok
    simp [atW,live]
  · rename_i no
    rw [if_neg no]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.exists,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,found,_,live,_,_,_,_,rfl,_⟩ := ok
    simp [load,found,live]

theorem clauses (record : Heap.Contracts.record t spelling .VecPush = some g)
    (ok : room s q = some true) : Clauses p g s [.Mut q,.Value o] := by
  have saved := record
  cases record
  intro op h _
  change some HeapOp.VecPush = some op at h
  cases h
  refine ⟨⟨_,_,_,saved,rfl⟩,?_⟩
  intro vs looks back m c lent asked
  change lend p _ s 0 [⟨0,.RefMut⟩,⟨1,.Value⟩] [.Mut q,.Value o] = _ at lent
  simp only [lend,pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Prod.exists] at lent
  obtain ⟨_,_,_,_,⟨_,_,got,rfl,rfl,rfl,rfl⟩,_,_,_,_,later,rfl,rfl,rfl,rfl⟩ := lent
  obtain ⟨id,cap,xs,found,spare⟩ := reserved ok
  rw [taken got] at found
  cases found
  obtain ⟨_,_,_,_,⟨_,_,_,rfl,rfl,rfl,rfl⟩,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := later
  cases asked
  exact ⟨spare,trivial⟩

theorem noIndex (s : Store) (q : Place) (o : Operand) : Disjoint s [.Mut q,.Value o] := by
  have right : fork q.proj [] = none := by
    cases q.proj with
    | nil => rfl
    | cons x _ => cases x <;> rfl
  cases o <;> simp [Disjoint,duties,uses,pairs,clash,right]

theorem checked {c : Config Window} {state : State} {M : Nat → Nat} {w next : Window}
    {x : Stmt} {k : Spine Window} {dst : Option Nat} {i : Nat} {ghosts : List Spec}
    (inv : Inv places p M c state)
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (kind : x.kind = .Call dst (.Fn i) [.Mut q,.Value o] ghosts)
    (here : p.fns[state.live.fid]? = some f) (fn : p.fns[i]? = some g)
    (record : Heap.Contracts.record t spelling .VecPush = some g)
    (ok : room state.live.store q = some true) : Sound p f g state.live.store [.Mut q,.Value o] :=
  sound inv top found kind here fn (noIndex _ _ _) (clauses record ok)

/-- The comparison on a full vector fails and the operation refuses it. -/
theorem full (found : Full.view s q false = some (.node (.vec id xs.length) xs)) (x : Value) :
    room s q = some false ∧ operate .VecPush [.node (.vec id xs.length) xs,x] = none := by
  simp [capacity found,operate]

/-- With space for one, any element can be appended without a change
    in storage identity or capacity. -/
theorem append (found : Full.view s q false = some (.node (.vec id cap) xs)) (x : Value)
    (ok : room s q = some true) :
    operate .VecPush [.node (.vec id cap) xs,x] =
      some ([.node (.vec id cap) (xs ++ [x]),empty],[],unit) := by
  rw [capacity found] at ok
  exact if_pos (of_decide_eq_true (Option.some.inj ok))

#print axioms capacity
#print axioms reserved
#print axioms clauses
#print axioms checked
#print axioms full
#print axioms append

end Push
end Makoto.S1.Raw.Full.Calls.Separation.Generic
