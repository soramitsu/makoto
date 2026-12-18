import Words

/-! Address-free Core values. The validator establishes slot types,
copyability and admissible projections. An absent slot or malformed
projection here fails closed, even on a path with no postconditions. -/
namespace Makoto.S1

inductive Value where
  | unit
  | scalar (v : Scalar)
  | record (id : Nat) (fields : List Value)
  | variant (id tag : Nat) (fields : List Value)
  | optional (payload : Option Value)
  | array (xs : List Value)
  | vector (xs : List Value) (cap : Nat)
  | box (v : Value)
  | shared (v : Value)
  | mutex (id : Nat)
  | atomic (id : Nat)
  | task (id : Nat)

def Value.num (t : Ty) (n : Int) := Value.scalar (.num t n)

def Value.tag : Value → Option Nat
  | .variant _ k _ => some k
  | .optional o => some (if o.isSome then 1 else 0)
  | _ => none

def Value.elems : Value → Option (List Value)
  | .array xs | .vector xs _ => some xs
  | _ => none

abbrev Frame := Nat → Option Value

def setSlot (s : Frame) (dst : Nat) (v : Option Value) : Frame :=
  fun i => if i = dst then v else s i

theorem slot_frame {i j : Nat} (s : Frame) (v : Option Value) (h : i ≠ j) :
    setSlot s j v i = s i := if_neg h

inductive Operand where
  | copy (i : Nat)
  | move (i : Nat)
  | const (v : Value)

def operand (s : Frame) : Operand → Option (Value × Frame)
  | .copy i => return (← s i, s)
  | .move i => return (← s i, setSlot s i none)
  | .const v => some (v,s)

def operands (s : Frame) : List Operand → Option (List Value × Frame)
  | [] => some ([],s)
  | o::os => do
    let (v,t) ← operand s o
    let (vs,u) ← operands t os
    return (v::vs,u)

theorem move_consumes {s t : Frame} {i : Nat} {v : Value}
    (h : operand s (.move i) = some (v,t)) : t i = none ∧ ∀ j, j ≠ i → t j = s j := by
  cases e : s i <;> simp [operand,e] at h
  rw [← h.2]
  exact ⟨if_pos rfl, fun _ ne => slot_frame _ _ ne⟩

inductive Proj where
  | field (i : Nat)
  | index (slot : Nat)
  | deref
  | variant (tag : Nat)
  | range (lo hi : Nat)

structure Place where
  root : Nat
  path : List Proj

def index (s : Frame) (i : Nat) : Option Nat := do
  let some (.scalar (.num .usize n)) := s i | none
  guard (0 ≤ n)
  return n.toNat

/-- A projected value and the operation to restore it into this root.
Ranges are terminal. Shared contents can only be read. -/
structure View where
  value : Value
  replace : Value → Option Value

def View.child (v : View) (x : Value) (put : Value → Value) : View :=
  ⟨x, fun y => v.replace (put y)⟩

def window (v : View) (xs : List Value) (build : List Value → Value)
    (lo hi : Nat) : Option View := do
  guard (lo ≤ hi && hi ≤ xs.length)
  return ⟨.array ((xs.drop lo).take (hi-lo)), fun w => do
    let .array ys := w | none
    guard (ys.length == hi-lo)
    v.replace (build (xs.take lo ++ ys ++ xs.drop hi))⟩

def descend (s : Frame) (v : View) : List Proj → Option View
  | [] => some v
  | .field i :: rest => do
    let .record k xs := v.value | none
    descend s (v.child (← xs[i]?) fun y => .record k (xs.set i y)) rest
  | .index slot :: rest => do
    let i ← index s slot
    match v.value with
    | .array xs => descend s (v.child (← xs[i]?) fun y => .array (xs.set i y)) rest
    | .vector xs cap => descend s (v.child (← xs[i]?) fun y => .vector (xs.set i y) cap) rest
    | _ => none
  | .variant k :: .field i :: rest => do
    match v.value with
    | .variant id j xs =>
      guard (k == j)
      descend s (v.child (← xs[i]?) fun y => .variant id j (xs.set i y)) rest
    | .optional (some x) =>
      guard (k == 1 && i == 0)
      descend s (v.child x fun y => .optional (some y)) rest
    | _ => none
  | .deref :: rest =>
    match v.value with
    | .box x => descend s (v.child x .box) rest
    | .shared x => descend s ⟨x,fun _ => none⟩ rest
    | _ => none
  | [.range l h] => do
    let lo ← index s l
    let hi ← index s h
    match v.value with
    | .array xs => window v xs .array lo hi
    | .vector xs cap => window v xs (fun ys => .vector ys cap) lo hi
    | _ => none
  | _ => none

def view (s : Frame) (p : Place) : Option View := do
  descend s ⟨← s p.root,some⟩ p.path

-- A whole-root assignment may initialize a slot. Projected updates
-- recompute the view on the current root, preserving prior write-backs.
def assign (s : Frame) (p : Place) (x : Value) : Option Frame := do
  if p.path.isEmpty then return setSlot s p.root (some x)
  let updated ← (← view s p).replace x
  return setSlot s p.root (some updated)

theorem assign_frame {s t : Frame} {p : Place} {x : Value} (ok : assign s p x = some t)
    {j : Nat} (ne : j ≠ p.root) : t j = s j := by
  unfold assign at ok
  split at ok
  · cases ok
    exact slot_frame _ _ ne
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact slot_frame _ _ ne

theorem splice_frame {α : Type} {xs ys : List α} {lo hi : Nat} (order : lo ≤ hi)
    (endOk : hi ≤ xs.length) (size : ys.length = hi-lo) :
    let zs := xs.take lo ++ ys ++ xs.drop hi
    zs.length = xs.length ∧ ∀ i, i < lo ∨ hi ≤ i → zs[i]? = xs[i]? := by
  have len : (xs.take lo).length = lo := by simp; omega
  have len' : (xs.take lo ++ ys).length = hi := by rw [List.length_append,len,size]; omega
  constructor
  · simp [List.length_append,len,size]; omega
  · intro i outside
    rcases outside with left | right
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt left]
    · rw [List.getElem?_append_right (by omega), len', List.getElem?_drop, Nat.add_sub_of_le right]

end Makoto.S1
