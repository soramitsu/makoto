import DataCallGenericPush

/-! The other two published vector preconditions. The checked caller
    reads the index or source slice from a root distinct from the vector.
    The loan can write the vector but cannot change that second argument. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

namespace Vector

def root (i : Nat) : Place := ⟨i,[]⟩

def canRemove (s : Store) (q : Place) (i : Nat) : Option Bool := do
  let v ← Full.view s q false
  let k ← load s (root i)
  let .ok (.node (.bit b) []) := binary .Lt k (number v.children.length .Usize) | none
  return b

def canExtend (s : Store) (q : Place) (i : Nat) : Option Bool := do
  let v ← Full.view s q false
  let a ← Full.view s (root i) true
  let (_,_,cap) ← operate .VecCapacity [v]
  let n := v.children.length + a.children.length
  guard (n < 2^64)
  let .ok (.node (.bit b) []) := binary .Le (number n .Usize) cap | none
  return b

variable {s m : Store} {q : Place} {p : Program} {f g : Func} {t : Ty} {spelling : String}
  {i cap : Nat} {xs ys : List Value} {id : Option Nat}

theorem removeTest {n : Nat} (v : Full.view s q false = some (.node (.vec id cap) xs))
    (atI : load s (root i) = some (number n .Usize)) : canRemove s q i = some (decide (n < xs.length)) := by
  simp [canRemove,v,atI,binary,Value.children,number,ordered,require,shifts,
    Bind.bind,Except.bind,pure,Except.pure,bit]

theorem extendTest (v : Full.view s q false = some (.node (.vec id cap) xs))
    (atI : Full.view s (root i) true = some (.node .array ys)) :
    canExtend s q i = some true ↔ xs.length + ys.length < 2^64 ∧ xs.length + ys.length ≤ cap := by
  simp [canExtend,v,atI,operate,binary,Value.children,number,ordered,require,shifts,
    Bind.bind,Except.bind,pure,Except.pure,bit,Option.bind_eq_some_iff,Static.guarded]
  omega

theorem loadSame (same : Same i s m) : load m (root i) = load s (root i) := by
  simp [load,root,Full.locate,same.2,resolve,get]

theorem viewSame (same : Same i s m) : Full.view m (root i) true = Full.view s (root i) true := by
  simp [Full.view,partly,rowAt,cut,root,Full.locate,same.2,resolve,get]

theorem removeClauses (record : Heap.Contracts.record t spelling .VecRemove = some g)
    (other : i ≠ q.localId) (ok : canRemove s q i = some true) :
    Clauses p g s [.Mut q,.Value (.Copy i)] := by
  have saved := record
  cases record
  intro op tag _
  change some HeapOp.VecRemove = some op at tag
  cases tag
  refine ⟨⟨_,_,_,saved,rfl⟩,?_⟩
  intro vs looks back u c lent asked
  change lend p _ s 0 [⟨0,.RefMut⟩,⟨1,.Value⟩] [.Mut q,.Value (.Copy i)] = _ at lent
  simp only [lend,pass,readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Prod.exists] at lent
  obtain ⟨_,_,_,_,⟨v,m,got,rfl,rfl,rfl,rfl⟩,_,_,_,_,later,rfl,rfl,rfl,rfl⟩ := lent
  obtain ⟨_,_,_,_,⟨_,_,⟨k,index,_,_,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := later
  change load m (root i) = some k at index
  rw [loadSame (takeSame other got)] at index
  obtain ⟨kind,elems⟩ := v
  cases kind <;> try contradiction
  simp only [request,Option.map_eq_some_iff] at asked
  obtain ⟨n,kis,rfl⟩ := asked
  unfold word at kis
  split at kis <;> try contradiction
  split at kis <;> try contradiction
  rename_i z _ pos
  cases kis
  have read := removeTest (i := i) (n := z.toNat) (Push.taken got) (by simpa [number,Int.toNat_of_nonneg pos] using index)
  rw [read] at ok
  change z.toNat < elems.length ∧ True
  exact ⟨of_decide_eq_true (Option.some.inj ok),trivial⟩

theorem extendClauses (record : Heap.Contracts.record t spelling .VecExtendFromSlice = some g)
    (other : i ≠ q.localId) (ok : canExtend s q i = some true) :
    Clauses p g s [.Mut q,.Shared (root i)] := by
  have saved := record
  cases record
  intro op tag _
  change some HeapOp.VecExtendFromSlice = some op at tag
  cases tag
  refine ⟨⟨_,_,_,saved,rfl⟩,?_⟩
  intro vs looks back u c lent asked
  change lend p _ s 0 [⟨0,.RefMut⟩,⟨1,.Ref⟩] [.Mut q,.Shared (root i)] = _ at lent
  simp only [lend,pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Prod.exists] at lent
  obtain ⟨_,_,_,_,⟨v,m,got,rfl,rfl,rfl,rfl⟩,_,_,_,_,later,rfl,rfl,rfl,rfl⟩ := lent
  obtain ⟨_,_,_,_,⟨a,src,rfl,rfl,rfl,rfl⟩,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := later
  change Full.view m (root i) true = some a at src
  rw [viewSame (takeSame other got)] at src
  obtain ⟨kind,elems⟩ := v
  obtain ⟨k,stuff⟩ := a
  cases kind <;> try contradiction
  cases k <;> try contradiction
  cases asked
  exact ⟨((extendTest (Push.taken got) src).mp ok).2,trivial⟩

variable {c : Config Window} {state : State} {M : Nat → Nat} {w next : Window}
    {x : Stmt} {k : Spine Window} {dst : Option Nat} {callee : Nat} {ghosts : List Spec}

theorem removeChecked (inv : Inv places p M c state)
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (kind : x.kind = .Call dst (.Fn callee) [.Mut q,.Value (.Copy i)] ghosts)
    (here : p.fns[state.live.fid]? = some f) (fn : p.fns[callee]? = some g)
    (record : Heap.Contracts.record t spelling .VecRemove = some g)
    (other : i ≠ q.localId) (ok : canRemove state.live.store q i = some true) :
    Sound p f g state.live.store [.Mut q,.Value (.Copy i)] :=
  sound inv top found kind here fn (Push.noIndex _ _ _) (removeClauses record other ok)

theorem extendChecked (inv : Inv places p M c state)
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (kind : x.kind = .Call dst (.Fn callee) [.Mut q,.Shared (root i)] ghosts)
    (here : p.fns[state.live.fid]? = some f) (fn : p.fns[callee]? = some g)
    (record : Heap.Contracts.record t spelling .VecExtendFromSlice = some g)
    (other : i ≠ q.localId) (ok : canExtend state.live.store q i = some true) :
    Sound p f g state.live.store [.Mut q,.Shared (root i)] := by
  refine sound inv top found kind here fn ?_ (extendClauses record other ok)
  simp [Disjoint,duties,uses,pairs,clash,root,other.symm]

theorem atLength (v : Full.view s q false = some (.node (.vec id cap) xs))
    (atI : load s (root i) = some (number xs.length .Usize)) : canRemove s q i = some false := by
  simp [removeTest v atI]

theorem exactFill (v : Full.view s q false = some (.node (.vec id cap) xs))
    (atI : Full.view s (root i) true = some (.node .array ys))
    (fits : cap < 2^64) (exactly : xs.length + ys.length = cap) :
    canExtend s q i = some true := (extendTest v atI).mpr ⟨by omega,by omega⟩

theorem overfill (v : Full.view s q false = some (.node (.vec id cap) xs))
    (atI : Full.view s (root i) true = some (.node .array ys))
    (large : cap < xs.length + ys.length) : canExtend s q i ≠ some true :=
  fun ok => Nat.not_le_of_lt large ((extendTest v atI).mp ok).2

#print axioms removeChecked
#print axioms extendChecked
#print axioms atLength
#print axioms exactFill
#print axioms overfill

end Vector
end Makoto.S1.Raw.Full.Calls.Separation.Generic
