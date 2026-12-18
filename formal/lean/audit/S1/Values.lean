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
  -- Internal ⊥ for a component after Drop, never a Core operand.
  | vacant

def Value.num (t : Ty) (n : Int) := Value.scalar (.num t n)

def Value.tag : Value → Option Nat
  | .variant _ k _ => some k
  | .optional o => some (if o.isSome then 1 else 0)
  | _ => none

def Value.elems : Value → Option (List Value)
  | .array xs | .vector xs _ => some xs
  | _ => none

-- Equality of Copy aggregates includes nominal ids and every payload.
mutual
  def Value.same : Value → Value → Bool
    | .unit, .unit | .vacant, .vacant => true
    | .scalar x, .scalar y => decide (x = y)
    | .record i xs, .record j ys => i == j && sameFields xs ys
    | .variant i k xs, .variant j l ys => i == j && k == l && sameFields xs ys
    | .array xs, .array ys => sameFields xs ys
    | .vector xs n, .vector ys m => n == m && sameFields xs ys
    | .optional x, .optional y => samePayload x y
    | .box x, .box y | .shared x, .shared y => x.same y
    | .mutex i, .mutex j | .atomic i, .atomic j | .task i, .task j => i == j
    | _, _ => false

  def samePayload : Option Value → Option Value → Bool
    | none, none => true
    | some x, some y => x.same y
    | _, _ => false

  def sameFields : List Value → List Value → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.same y && sameFields xs ys
    | _, _ => false
end

mutual
  theorem Value.same_iff (x y : Value) : x.same y = true ↔ x = y := by
    cases x <;> cases y <;>
      simp [Value.same, samePayload_iff, sameFields_iff, Value.same_iff, and_comm, and_assoc]

  theorem samePayload_iff (a b : Option Value) : samePayload a b = true ↔ a = b := by
    cases a <;> cases b <;> simp [samePayload, Value.same_iff]

  theorem sameFields_iff (xs ys : List Value) : sameFields xs ys = true ↔ xs = ys := by
    cases xs <;> cases ys <;> simp [sameFields, sameFields_iff, Value.same_iff]
end

-- The type table (including inactive variants and struct flags) is
-- validated separately. These are the checks visible on erased values.
inductive Access where
  | read | copy | release
  deriving BEq

mutual
  def Value.allowed (mode : Access) : Value → Bool
    | .vacant => false
    | .task _ => mode == .read
    | .mutex _ | .atomic _ => mode != .copy
    | .box x | .shared x => mode != .copy && x.allowed mode
    | .vector xs cap => mode != .copy && xs.length ≤ cap && allowedAll mode xs
    | .array xs | .variant _ _ xs | .record _ xs => allowedAll mode xs
    | .optional (some v) => v.allowed mode
    | _ => true

  def allowedAll (mode : Access) : List Value → Bool
    | [] => true
    | x :: xs => x.allowed mode && allowedAll mode xs
end

def Value.mustCopy : Value → Bool
  | .unit | .scalar _ => true
  | _ => false

def Value.literal : Value → Bool
  | .unit | .scalar (.flag _) => true
  | .scalar (.num t n) => decide (t.Fits n)
  | _ => false

abbrev Frame := Nat → Option Value

def setSlot (s : Frame) (dst : Nat) (v : Option Value) : Frame :=
  fun i => if i = dst then v else s i

theorem slot_frame {i j : Nat} (s : Frame) (v : Option Value) (h : i ≠ j) :
    setSlot s j v i = s i := if_neg h

inductive Operand where
  | copy (i : Nat)
  | move (i : Nat)
  | const (v : Value)

def readSlot (s : Frame) (i : Nat) (mode : Access := .read) : Option Value := do
  let x ← s i
  guard (x.allowed mode)
  return x

def operand (s : Frame) : Operand → Option (Value × Frame)
  | .copy i => return (← readSlot s i .copy, s)
  | .move i => do
    let v ← readSlot s i
    if v.mustCopy then none else return (v, setSlot s i none)
  | .const v => if v.literal then some (v,s) else none

def operands (s : Frame) : List Operand → Option (List Value × Frame)
  | [] => some ([],s)
  | o::os => do
    let (v,t) ← operand s o
    let (vs,u) ← operands t os
    return (v::vs,u)

theorem move_consumes {s t : Frame} {i : Nat} {v : Value}
    (h : operand s (.move i) = some (v,t)) : t i = none ∧ ∀ j, j ≠ i → t j = s j := by
  cases e : readSlot s i with
  | none => simp [operand,e] at h
  | some x =>
    cases c : x.mustCopy <;> simp [operand,e,c] at h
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
  guard (Ty.usize.Fits n)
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

-- A raw view also addresses a dropped component so that Assign can
-- reinitialise it. Reading checks the selected subtree, not its siblings.
def readView (s : Frame) (p : Place) (mode : Access := .read) : Option View := do
  let v ← view s p
  if v.value.allowed mode then return v else none

theorem readView_allowed {s : Frame} {p : Place} {mode : Access} {v : View}
    (h : readView s p mode = some v) : view s p = some v ∧ v.value.allowed mode = true := by
  cases e : view s p with
  | none => simp [readView,e] at h
  | some u =>
    cases a : u.value.allowed mode <;> simp [readView,e,a] at h
    subst v
    exact ⟨rfl,a⟩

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

-- When every field of a nonempty struct has been dropped, the validator
-- also marks the entire struct uninitialised (normalise_holes).
mutual
  def Value.empty : Value → Bool
    | .vacant => true
    | .record _ (x :: xs) => x.empty && emptyFields xs
    | _ => false

  def emptyFields : List Value → Bool
    | [] => true
    | x :: xs => x.empty && emptyFields xs
end

-- The interpreter may retain bytes until the next overwrite. Core
-- §6.4 leaves ⊥ at this place so no future read can observe those bytes.
def dropPlace (s : Frame) (p : Place) : Option Frame := do
  let v ← readView s p .release
  if v.value.mustCopy then none else
    let hole := match p.path.getLast?, v.value with
      | some (.range ..), .array xs => Value.array (List.replicate xs.length .vacant)
      | _, _ => .vacant
    let r ← v.replace hole
    return setSlot s p.root (if r.empty then none else some r)

theorem drop_frame {s t : Frame} {p : Place} (ok : dropPlace s p = some t)
    {j : Nat} (ne : j ≠ p.root) : t j = s j := by
  obtain ⟨v,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact slot_frame _ _ ne

theorem drop_root {s t : Frame} {i : Nat} (ok : dropPlace s ⟨i,[]⟩ = some t) :
    t i = none := by
  obtain ⟨v,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  have viewEq := (readView_allowed h).1
  cases e : s i with
  | none => simp [view,e] at viewEq
  | some x =>
    simp [view,e,descend] at viewEq
    subst v
    cases hx : x.mustCopy <;> simp [hx] at ok
    rw [← ok]
    exact if_pos rfl

private theorem allowed_member {mode : Access} {xs : List Value} {x : Value}
    (ok : allowedAll mode xs = true) (member : x ∈ xs) : x.allowed mode = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [allowedAll, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp member with rfl | h
    · exact ok.1
    · exact ih ok.2 h

-- As long as the entire struct has not been released, a field can be
-- initialised again. Every other field has its previous read result.
theorem drop_field {s : Frame} {r k i : Nat} {xs : List Value} {x : Value}
    (root : s r = some (.record k xs)) (atI : xs[i]? = some x)
    (live : x.allowed .release = true) (affine : x.mustCopy = false)
    (remains : (Value.record k (xs.set i .vacant)).empty = false) :
    let t := setSlot s r (some (.record k (xs.set i .vacant)))
    dropPlace s ⟨r,[.field i]⟩ = some t ∧
    readView t ⟨r,[.field i]⟩ = none ∧ readSlot t r = none ∧
    (∀ j, i ≠ j → (readView t ⟨r,[.field j]⟩).map View.value =
      (readView s ⟨r,[.field j]⟩).map View.value) ∧
    ∀ v, assign t ⟨r,[.field i]⟩ v = assign s ⟨r,[.field i]⟩ v := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atI
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [dropPlace,readView,view,descend,root,atI,View.child,live,affine,remains]
  · simp [readView,view,descend,setSlot,List.getElem?_set_self bound,View.child,Value.allowed]
  · have vacant : Value.vacant ∈ xs.set i .vacant :=
      List.mem_of_getElem? (List.getElem?_set_self bound)
    have bad : allowedAll .read (xs.set i .vacant) = false := by
      cases e : allowedAll .read (xs.set i .vacant) with
      | false => rfl
      | true => have := allowed_member e vacant; contradiction
    simp [readSlot,setSlot,Value.allowed,bad,guard]
  · intro j ne
    cases h : xs[j]? <;> simp [readView,view,descend,setSlot,root,List.getElem?_set_ne ne,h,View.child]
  · intro v
    simp [assign,view,descend,View.child,root,setSlot,atI,List.getElem?_set_self bound]
    funext j
    by_cases e : j = r <;> simp [setSlot,e]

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
