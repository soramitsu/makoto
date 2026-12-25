import DataFullRun
import Heap

/-! The operations on vectors and slices that need no new storage. An
    operation acts on the store of its parameters and ends in the same step.
    What it needs beyond the types of its parameters is `permits`, the
    precondition of its contract. Reservation, boxes and shared cells are not
    here, because they create a storage identity. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The operation behind a declaration without a body. -/
def opOf (g : Func) : Option HeapOp :=
  match g.body,g.intrinsic with
  | none,some (.Heap op) => some op
  | _,_ => none

theorem opBody {g : Func} {op : HeapOp} (is : opOf g = some op) : g.body = none := by
  unfold opOf at is
  split at is <;> simp_all

/-- A value of type `usize`. -/
def word : Value → Option Nat
  | .node (.number n .Usize) [] => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- The final values of the parameters, the identities of dropped elements,
    and the result. A parameter that was moved leaves a hole. -/
abbrev Effect := List Value × List Nat × Value

def operate (op : HeapOp) (vs : List Value) : Option Effect :=
  match op,vs with
  | .VecNew,[] => some ([],[],.node (.vec none 0) [])
  | .VecPush,[.node (.vec i c) xs,x] =>
    if xs.length < c then some ([.node (.vec i c) (xs ++ [x]),empty],[],unit) else none
  | .VecPop,[.node (.vec i c) xs] =>
    match xs.getLast? with
    | none => some ([.node (.vec i c) xs],[],.node .none [])
    | some x => some ([.node (.vec i c) xs.dropLast],[],.node .some [x])
  | .VecInsert,[.node (.vec i c) xs,k,x] => do
    let j ← word k
    if j ≤ xs.length ∧ xs.length < c then some ([.node (.vec i c) (xs.take j ++ x :: xs.drop j),k,empty],[],unit) else none
  | .VecRemove,[.node (.vec i c) xs,k] => do
    let j ← word k
    let x ← xs[j]?
    return ([.node (.vec i c) (xs.eraseIdx j),k],[],x)
  | .VecSwapRemove,[.node (.vec i c) xs,k] => do
    let j ← word k
    let x ← xs[j]?
    let last ← xs.getLast?
    return ([.node (.vec i c) (xs.dropLast.set j last),k],[],x)
  | .VecTruncate,[.node (.vec i c) xs,k] => do
    let j ← word k
    return ([.node (.vec i c) (xs.take j),k],(xs.drop j).flatMap Value.owners,unit)
  | .VecExtendFromSlice,[.node (.vec i c) xs,.node .array ys] =>
    if xs.length + ys.length ≤ c ∧ ys.flatMap Value.owners = [] then
      some ([.node (.vec i c) (xs ++ ys),.node .array ys],[],unit)
    else none
  | .VecReverse,[.node .array xs] => some ([.node .array xs.reverse],[],unit)
  | .VecCapacity,[.node (.vec i c) xs] => some ([.node (.vec i c) xs],[],number c .Usize)
  | .SliceSwap,[.node .array xs,a,b] => do
    let i ← word a
    let j ← word b
    let x ← xs[i]?
    let y ← xs[j]?
    return ([.node .array ((xs.set i y).set j x),a,b],[],unit)
  | .MemReplace,[x,y] => some ([y,empty],[],x)
  | .MemSwap,[x,y] => some ([y,x],[],unit)
  | _,_ => none

/-- What the contract requires of the arguments. These are the clauses of
    `HeapRecords.record` and of the interpreter. -/
def permits (op : HeapOp) (vs : List Value) : Bool :=
  match op,vs with
  | .VecPush,[.node (.vec _ c) xs,_] => decide (xs.length < c)
  | .VecInsert,[.node (.vec _ c) xs,k,_] => (word k).all fun j => decide (j ≤ xs.length ∧ xs.length < c)
  | .VecRemove,[.node _ xs,k] | .VecSwapRemove,[.node _ xs,k] => (word k).all fun j => decide (j < xs.length)
  | .VecExtendFromSlice,[.node (.vec _ c) xs,.node _ ys] => decide (xs.length + ys.length ≤ c)
  | .SliceSwap,[.node _ xs,a,b] => (word a).all (fun i => decide (i < xs.length)) && (word b).all fun j => decide (j < xs.length)
  | _,_ => true

/-! No identity appears or disappears. -/

def labels (vs : List Value) : List Nat := vs.flatMap Value.owners

theorem noLabels : unit.owners = [] ∧ empty.owners = [] ∧ (∀ n t, (number n t).owners = []) := by
  simp [Value.owners,Kind.owns,number]

theorem wordFree {v : Value} {n : Nat} (h : word v = some n) : v.owners = [] := by
  unfold word at h
  split at h <;> simp_all [Value.owners,Kind.owns]

theorem setCount {a i : Nat} {xs : List Value} {x y : Value} (at' : xs[i]? = some x) :
    (labels (xs.set i y)).count a + x.owners.count a = (labels xs).count a + y.owners.count a := by
  induction xs generalizing i with
  | nil => simp at at'
  | cons z xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
      subst at'
      simp only [labels,List.set_cons_zero,List.flatMap_cons,List.count_append]; omega
    | succ i =>
      have := ih (by simpa using at')
      simp only [labels,List.set_cons_succ,List.flatMap_cons,List.count_append] at this ⊢; omega

theorem eraseCount {a i : Nat} {xs : List Value} {x : Value} (at' : xs[i]? = some x) :
    (labels (xs.eraseIdx i)).count a + x.owners.count a = (labels xs).count a := by
  induction xs generalizing i with
  | nil => simp at at'
  | cons z xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
      subst at'
      simp only [labels,List.eraseIdx_cons_zero,List.flatMap_cons,List.count_append]; omega
    | succ i =>
      have := ih (by simpa using at')
      simp only [labels,List.eraseIdx_cons_succ,List.flatMap_cons,List.count_append] at this ⊢; omega

theorem swapCount {a i : Nat} {xs : List Value} {x y : Value} (at' : xs[i]? = some x) (last : xs.getLast? = some y) :
    (labels (xs.dropLast.set i y)).count a + x.owners.count a = (labels xs).count a := by
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat]
  have all : (labels (ys ++ [y])).count a = (labels ys).count a + y.owners.count a := by simp [labels,List.count_append]
  by_cases near : i < ys.length
  · have := setCount (a := a) (y := y) (by rwa [List.getElem?_append_left near] at at')
    omega
  · have : i = ys.length := by
      have := (List.getElem?_eq_some_iff.mp at').choose
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega
    subst this
    simp only [List.getElem?_concat_length,Option.some.injEq] at at'
    subst at'
    rw [List.set_eq_of_length_le (Nat.le_refl _),all]

theorem exchangeCount {a i j : Nat} {xs : List Value} {x y : Value} (left : xs[i]? = some x) (right : xs[j]? = some y) :
    (labels ((xs.set i y).set j x)).count a = (labels xs).count a := by
  have one := setCount (a := a) (y := y) left
  have now : (xs.set i y)[j]? = some y := by
    rw [List.getElem?_set]
    split
    · rename_i same
      subst same
      simp [(List.getElem?_eq_some_iff.mp left).choose]
    · exact right
  have two := setCount (a := a) (y := x) now
  omega

theorem lastCount {a : Nat} {xs : List Value} {x : Value} (h : xs.getLast? = some x) :
    (labels xs.dropLast).count a + x.owners.count a = (labels xs).count a := by
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp [labels,List.count_append]

theorem splitCount' {a j : Nat} {xs : List Value} :
    (labels (xs.take j)).count a + (labels (xs.drop j)).count a = (labels xs).count a := by
  rw [← List.count_append,labels,labels,labels,← List.flatMap_append,List.take_append_drop]

theorem nodeCount {a : Nat} {k : Kind} {xs : List Value} : (Value.node k xs).owners.count a = k.owns.count a + (labels xs).count a := by
  rw [Value.owners,List.count_append]; rfl

theorem reverseCount {a : Nat} {xs : List Value} : (labels xs.reverse).count a = (labels xs).count a :=
  (List.Perm.flatMap_right _ (List.reverse_perm xs)).count_eq a

/-- Every operation passes the identities of its arguments on, each once. -/
theorem operateCount {op : HeapOp} {vs ws : List Value} {dead : List Nat} {v : Value} (ok : operate op vs = some (ws,dead,v)) (a : Nat) :
    (labels ws).count a + dead.count a + v.owners.count a = (labels vs).count a := by
  have one : ∀ {x : Value} {xs : List Value}, (labels (x::xs)).count a = x.owners.count a + (labels xs).count a := by
    intro x xs; simp [labels,List.count_append]
  have nil : (labels []).count a = 0 := rfl
  have none : empty.owners.count a = 0 ∧ unit.owners.count a = 0 := by rw [noLabels.1,noLabels.2.1]; exact ⟨rfl,rfl⟩
  have more : ∀ {xs ys : List Value}, (labels (xs ++ ys)).count a = (labels xs).count a + (labels ys).count a := by
    intro xs ys; simp [labels,List.count_append]
  unfold operate at ok
  split at ok <;> try contradiction
  · cases ok; simp [labels,Value.owners,Kind.owns]
  · split at ok <;> cases ok
    simp only [one,nil,none,nodeCount,more,List.count_nil]; omega
  · split at ok <;> cases ok
    · simp [one,nil,Value.owners,Kind.owns]
    · rename_i h
      have := lastCount (a := a) h
      simp only [one,nil,nodeCount,Kind.owns,List.count_nil]; omega
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨j,at',ok⟩ := ok
    split at ok <;> cases ok
    rename_i xs _ _ _
    have := splitCount' (a := a) (j := j) (xs := xs)
    simp only [one,nil,none,nodeCount,more,List.count_nil]; omega
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨j,_,x,at',rfl,rfl,rfl⟩ := ok
    have := eraseCount (a := a) at'
    simp only [one,nil,nodeCount,List.count_nil]; omega
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨j,_,x,at',y,last,rfl,rfl,rfl⟩ := ok
    have := swapCount (a := a) at' last
    simp only [one,nil,nodeCount,List.count_nil]; omega
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨j,_,rfl,rfl,rfl⟩ := ok
    rename_i xs _ _
    have : (labels (xs.take j)).count a + ((xs.drop j).flatMap Value.owners).count a = (labels xs).count a := splitCount'
    simp only [one,nil,none,nodeCount]; omega
  · split at ok <;> cases ok
    rename_i h
    have : ∀ {ys : List Value}, ys.flatMap Value.owners = [] → (labels ys).count a = 0 := by
      intro ys h; rw [labels,h]; rfl
    have := this h.2
    simp only [one,nil,none,nodeCount,more,List.count_nil,this]; omega
  · cases ok
    simp only [one,nil,none,nodeCount,reverseCount,List.count_nil]
  · cases ok
    simp only [one,nil,nodeCount,number,Kind.owns,List.count_nil]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨i,_,j,_,x,left,y,right,rfl,rfl,rfl⟩ := ok
    have := exchangeCount (a := a) left right
    simp only [one,nil,none,nodeCount,List.count_nil]; omega
  · cases ok; simp only [one,nil,none,List.count_nil]; omega
  · cases ok; simp only [one,nil,none,List.count_nil]; omega

theorem operateLength {op : HeapOp} {vs ws : List Value} {dead : List Nat} {v : Value} (ok : operate op vs = some (ws,dead,v)) :
    ws.length = vs.length := by
  unfold operate at ok
  split at ok <;> try contradiction
  case h_2 | h_8 => split at ok <;> cases ok; rfl
  case h_3 => split at ok <;> cases ok <;> rfl
  case h_1 | h_9 | h_10 | h_12 | h_13 => cases ok; rfl
  case h_4 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    split at ok <;> cases ok; rfl
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  case h_5 => obtain ⟨_,_,_,_,rfl,_⟩ := ok; rfl
  case h_6 => obtain ⟨_,_,_,_,_,_,rfl,_⟩ := ok; rfl
  case h_7 => obtain ⟨_,_,rfl,_⟩ := ok; rfl
  case h_11 => obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := ok; rfl

/-! The same operations on lists, as `Heap` gives them. -/

def request (op : HeapOp) (vs : List Value) : Option (Heap.Call Value) :=
  match op,vs with
  | .VecNew,[] => some .vecNew
  | .VecPush,[.node (.vec _ c) xs,x] => some (.vecPush ⟨xs,c⟩ x)
  | .VecPop,[.node (.vec _ c) xs] => some (.vecPop ⟨xs,c⟩)
  | .VecInsert,[.node (.vec _ c) xs,k,x] => (word k).map (.vecInsert ⟨xs,c⟩ · x)
  | .VecRemove,[.node (.vec _ c) xs,k] => (word k).map (.vecRemove ⟨xs,c⟩ ·)
  | .VecSwapRemove,[.node (.vec _ c) xs,k] => (word k).map (.vecSwapRemove ⟨xs,c⟩ ·)
  | .VecTruncate,[.node (.vec _ c) xs,k] => (word k).map (.vecTruncate ⟨xs,c⟩ ·)
  | .VecExtendFromSlice,[.node (.vec _ c) xs,.node .array ys] => some (.vecExtendFromSlice ⟨xs,c⟩ ys)
  | .VecReverse,[.node .array xs] => some (.vecReverse xs)
  | .VecCapacity,[.node (.vec _ c) xs] => some (.vecCapacity ⟨xs,c⟩)
  | .SliceSwap,[.node .array xs,a,b] => do return .sliceSwap xs (← word a) (← word b)
  | .MemReplace,[x,y] => some (.memReplace x y)
  | .MemSwap,[x,y] => some (.memSwap x y)
  | _,_ => none

/-- The final values and the result carry what `Heap` replies. -/
def Told (vs ws : List Value) (v : Value) : Heap.Reply Value → Prop
  | .fresh w => ws = [] ∧ v = .node (.vec none w.cap) w.elems
  | .changed w => (∃ i, (vs[0]?).map Value.kind = some (.vec i w.cap) ∧ ws[0]? = some (.node (.vec i w.cap) w.elems)) ∧ v = unit
  | .popped x w => (∃ i, (vs[0]?).map Value.kind = some (.vec i w.cap) ∧ ws[0]? = some (.node (.vec i w.cap) w.elems)) ∧
      v = match x with | none => .node .none [] | some x => .node .some [x]
  | .removed x w => (∃ i, (vs[0]?).map Value.kind = some (.vec i w.cap) ∧ ws[0]? = some (.node (.vec i w.cap) w.elems)) ∧ v = x
  | .slice xs => ws[0]? = some (.node .array xs) ∧ v = unit
  | .capacity n => ws = vs ∧ v = number n .Usize
  | .replaced x y => ws[0]? = some y ∧ v = x
  | .swapped x y => ws = [x,y] ∧ v = unit
  | _ => False

/-- An operation runs where its precondition holds, and it does what `Heap`
    says. No operation here asks for storage, so the oracle is not used. -/
theorem operateHeap {op : HeapOp} {vs : List Value} {c : Heap.Call Value} (is : request op vs = some c)
    (plain : op = .VecExtendFromSlice → labels vs.tail = []) (oracle : Heap.Oracle) (k : Nat) :
    (permits op vs = true ↔ ∃ ws dead v, operate op vs = some (ws,dead,v)) ∧
    ∀ ws dead v, operate op vs = some (ws,dead,v) → ∃ r, Heap.run oracle k c = some (r,k) ∧ Told vs ws v r := by
  unfold request at is
  split at is <;> try contradiction
  case h_1 | h_10 | h_12 | h_13 => cases is; simp [permits,operate,Heap.run,Told,Value.kind]
  case h_9 => cases is; simp [permits,operate,Heap.run,Told]
  case h_2 =>
    cases is
    simp only [permits,operate,Heap.run,decide_eq_true_eq]
    split
    · rename_i room
      simp only [room,true_iff,Option.some.injEq]
      exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩⟩
    · rename_i full; simp [full]
  case h_3 =>
    cases is
    simp only [permits,operate,Heap.run,true_iff]
    split
    · rename_i gap
      refine ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => ?_⟩
      cases eq
      have : ∀ {xs : List Value}, xs.getLast? = none → xs = [] := by simp
      cases this gap
      exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩
    · rename_i last
      refine ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => ?_⟩
      cases eq
      rw [last]
      exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩
  case h_4 =>
    simp only [Option.map_eq_some_iff] at is
    obtain ⟨j,at',rfl⟩ := is
    simp only [permits,operate,at',Heap.run,Option.all_some,decide_eq_true_eq,Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i room
      simp only [room,and_self,true_iff,Option.some.injEq]
      exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩⟩
    · rename_i full; simp [full]
  case h_5 =>
    simp only [Option.map_eq_some_iff] at is
    obtain ⟨j,at',rfl⟩ := is
    simp only [permits,operate,at',Heap.run,Option.all_some,decide_eq_true_eq,Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i low
      simp only [low,true_iff,List.getElem?_eq_getElem low,Option.bind_some,Option.pure_def,Option.some.injEq]
      exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩⟩
    · rename_i high; simp [high]
  case h_6 =>
    simp only [Option.map_eq_some_iff] at is
    obtain ⟨j,at',rfl⟩ := is
    simp only [permits,operate,at',Heap.run,Option.all_some,decide_eq_true_eq,Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i xs _ low
      have last : xs.getLast? = some (xs[xs.length-1]'(by omega)) :=
        List.getLast?_eq_getElem?.trans (List.getElem?_eq_getElem (by omega))
      simp only [low,true_iff,List.getElem?_eq_getElem low,last,Option.bind_some,Option.pure_def,Option.some.injEq]
      exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩⟩
    · rename_i high; simp [high]
  case h_7 =>
    simp only [Option.map_eq_some_iff] at is
    obtain ⟨j,at',rfl⟩ := is
    simp only [permits,operate,at',Heap.run,true_iff,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq]
    exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩⟩
  case h_8 =>
    cases is
    have clean := plain rfl
    simp only [labels,List.tail_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,Value.owners,Kind.owns,List.nil_append] at clean
    simp only [permits,operate,Heap.run,decide_eq_true_eq,clean,and_true]
    split
    · rename_i room
      simp only [room,true_iff,Option.some.injEq]
      exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,⟨_,rfl,rfl⟩,rfl⟩⟩
    · rename_i full; simp [full]
  case h_11 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at is
    obtain ⟨i,at',j,at2,rfl⟩ := is
    simp only [permits,operate,at',at2,Heap.run,Option.all_some,Bool.and_eq_true,decide_eq_true_eq,Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i low
      split
      · rename_i low'
        simp only [low,low',and_self,true_iff,List.getElem?_eq_getElem low,List.getElem?_eq_getElem low',
          Option.bind_some,Option.pure_def,Option.some.injEq]
        exact ⟨⟨_,_,_,rfl⟩,fun ws dead v eq => by cases eq; exact ⟨_,rfl,rfl,rfl⟩⟩
      · rename_i high; simp [high]
    · rename_i high; simp [high]

/-- The precondition of the published contract is enough. -/
theorem permitsPre {op : HeapOp} {vs : List Value} {c : Heap.Call Value} (is : request op vs = some c) (pre : Heap.Pre c) :
    permits op vs = true := by
  unfold request at is
  split at is <;> try contradiction
  all_goals
    simp only [Option.map_eq_some_iff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at is
  case h_4 | h_5 | h_6 | h_7 => obtain ⟨j,at',rfl⟩ := is; simp_all [permits,Heap.Pre]
  case h_11 => obtain ⟨i,at',j,at2,rfl⟩ := is; simp_all [permits,Heap.Pre]
  all_goals subst is; simp_all [permits,Heap.Pre]

#print axioms operateCount
#print axioms operateHeap
#print axioms permitsPre
end Makoto.S1.Raw.Full.Calls
