import HeapRecords

/-! Interpret the closed heap fragment of Core Spec on the actual argument
and reply tuples. Sequence operations fail outside their domain.
The nonnegative fragment uses mathematical addition, never machine wrap. -/
namespace Makoto.S1.Heap.Contracts

open Schema
variable {α : Type}

/-- The specification value of an element is abstract. In particular
wrapping a payload in a Box or Shared does not change this value. -/
inductive Datum (α : Type) where
  | elem (x : α)
  | owner (v : Vec α)
  | seq (xs : List α)
  | opt (x : Option α)
  | num (n : Nat)
  | bit (b : Bool)
  | unit
  | invalid

structure Context (α : Type) where
  prior : List (Datum α)
  current : List (Datum α)
  result : Datum α
  bound : Datum α

def args : Call α → List (Datum α)
  | .vecNew => []
  | .vecTryReserve v n _ | .vecTruncate v n | .vecRemove v n | .vecSwapRemove v n =>
    [.owner v, .num n]
  | .vecPush v x => [.owner v, .elem x]
  | .vecPop v | .vecCapacity v => [.owner v]
  | .vecInsert v i x => [.owner v, .num i, .elem x]
  | .vecExtendFromSlice v xs => [.owner v, .seq xs]
  | .vecReverse xs => [.seq xs]
  | .sliceSwap xs i j => [.seq xs, .num i, .num j]
  | .boxTryNew x | .sharedTryNew x | .sharedClone x => [.elem x]
  | .memReplace x y | .memSwap x y => [.elem x, .elem y]

def value : Slot α → Datum α
  | .value x => .elem x
  | .vector v => .owner v
  | .slice xs => .seq xs

def output : Reply α → Datum α
  | .fresh v => .owner v
  | .reserved ok _ => .bit ok
  | .popped x _ | .allocated x => .opt x
  | .removed x _ | .cloned x | .replaced x _ => .elem x
  | .capacity n => .num n
  | .slice _ | .changed _ | .swapped _ _ => .unit

def entry (op : Call α) : Context α := ⟨args op, args op, .invalid, .invalid⟩

-- All mutable formals in this family form a prefix. Only this prefix
-- changes at return. Indices, by-value inputs and shared loans stay put.
def exit (op : Call α) (r : Reply α) : Context α :=
  ⟨args op, (writes r).map value ++ (args op).drop (inputs op).length, output r, .invalid⟩

theorem prefix_eq (op : Call α) :
    (args op).take (inputs op).length = (inputs op).map value := by cases op <;> rfl

theorem exit_eq {op : Call α} {r : Reply α} (h : Post op r) :
    (exit op r).current.take (inputs op).length = (writes r).map value ∧
    (exit op r).current.drop (inputs op).length = (args op).drop (inputs op).length := by
  have width : ((writes r).map value).length = (inputs op).length := by
    rw [List.length_map, writeCount h]
  simp only [exit]
  rw [← width, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

def concat : Datum α → Datum α → Datum α
  | .seq xs, .seq ys => .seq (xs ++ ys)
  | _, _ => .invalid

def update (a i b : Datum α) : Datum α :=
  match a, i, b with
  | .seq xs, .num k, .elem x => if k < xs.length then .seq (xs.set k x) else .invalid
  | _, _, _ => .invalid

def item (a i : Datum α) : Datum α :=
  match a, i with
  | .seq xs, .num k => if h : k < xs.length then .elem xs[k] else .invalid
  | _, _ => .invalid

def window (a i j : Datum α) : Datum α :=
  match a, i, j with
  | .seq xs, .num lo, .num hi =>
    if lo ≤ hi ∧ hi ≤ xs.length then .seq ((xs.take hi).drop lo) else .invalid
  | _, _, _ => .invalid

/-- Unhandled nodes and exhaustion both invalidate
the expression. Only the checked record fragment is used in the proof. -/
def eval : Nat → Context α → Spec → Datum α
  | 0, _, _ => .invalid
  | n+1, c, e =>
    match e.kind with
    | .Local i => c.current[i]?.getD .invalid
    | .Result => c.result
    | .Bound 0 => c.bound
    | .Old x => eval n {c with current := c.prior} x
    | .Int "0" => .num 0
    | .Int "1" => .num 1
    | .Bool b => .bit b
    | .Not x => match eval n c x with | .bit b => .bit (!b) | _ => .invalid
    | .Lift x => match eval n c x with | .num k => .num k | _ => .invalid
    | .Binary .Add x y =>
      match eval n c x, eval n c y with
      | .num i, .num j => .num (i+j)
      | _, _ => .invalid
    | .Capacity x => match eval n c x with | .owner v => .num v.cap | _ => .invalid
    | .View x =>
      match eval n c x with
      | .owner v => .seq v.elems
      | .seq xs => .seq xs
      | _ => .invalid
    | .SeqEmpty => .seq []
    | .SeqLen x => match eval n c x with | .seq xs => .num xs.length | _ => .invalid
    | .SeqPush x y =>
      match eval n c x, eval n c y with
      | .seq xs, .elem a => .seq (xs ++ [a])
      | _, _ => .invalid
    | .SeqConcat x y => concat (eval n c x) (eval n c y)
    | .SeqIndex x i => item (eval n c x) (eval n c i)
    | .SeqUpdate x i y => update (eval n c x) (eval n c i) (eval n c y)
    | .SeqSubrange x i j => window (eval n c x) (eval n c i) (eval n c j)
    | _ => .invalid

def compare (k : SpecBinOp) (x y : Datum α) : Prop :=
  match k, x, y with
  | .Eq, .seq xs, .seq ys => xs = ys
  | .Eq, .elem a, .elem b => a = b
  | .Eq, .num a, .num b => a = b
  | .Lt, .num a, .num b => a < b
  | .Le, .num a, .num b => a ≤ b
  | .Ge, .num a, .num b => b ≤ a
  | _, _, _ => False

/-- Only the selected match arm and the consequent of a true implication
need to be defined. A missing scrutinee or invalid guard is never false. -/
def holds : Nat → Context α → Spec → Prop
  | 0, _, _ => False
  | n+1, c, e =>
    match e.kind with
    | .Binary .Implies x y =>
      match eval n c x with
      | .bit b => b = true → holds n c y
      | _ => False
    | .Binary k x y => compare k (eval n c x) (eval n c y)
    | .Match x [⟨.Some (some ⟨0,_,_,none⟩),yes⟩, ⟨.None,no⟩] =>
      match eval n c x with
      | .opt (some a) => holds n {c with bound := .elem a} yes
      | .opt none => holds n c no
      | _ => False
    | _ => eval n c e = .bit true

def clauses (c : Context α) : List Clause → Prop
  | [] => True
  | e :: rest => holds 12 c e.prop ∧ clauses c rest

/-- Input formation alone. Spare capacity, valid positions and the
combined extension bound must come from the separate requires clauses. -/
def Formed : Call α → Prop
  | .vecTryReserve v n _ | .vecTruncate v n => v.Wf ∧ n ≤ usizeMax
  | .vecPush v _ | .vecPop v | .vecCapacity v => v.Wf
  | .vecInsert v i _ | .vecRemove v i | .vecSwapRemove v i => v.Wf ∧ i ≤ usizeMax
  | .vecExtendFromSlice v xs => v.Wf ∧ xs.length ≤ usizeMax
  | .vecReverse xs => xs.length ≤ usizeMax
  | .sliceSwap xs i j => xs.length ≤ usizeMax ∧ i ≤ usizeMax ∧ j ≤ usizeMax
  | .boxTryNew _ | .sharedTryNew _ | .sharedClone _ | .memReplace .. | .memSwap ..
  | .vecNew => True

def Requires (f : Func) (op : Call α) := Formed op ∧ clauses (entry op) f.requires

/-- Only type-correct combinations of result and mutable formals. No
relation between the old and new contents is assumed. -/
inductive Shape : Call α → Reply α → Prop where
  | new {v} : Shape .vecNew (.fresh v)
  | reserve {v n stride ok w} : Shape (.vecTryReserve v n stride) (.reserved ok w)
  | push {v x w} : Shape (.vecPush v x) (.changed w)
  | remove {v i x w} : Shape (.vecRemove v i) (.removed x w)
  | extend {v xs w} : Shape (.vecExtendFromSlice v xs) (.changed w)
  | capacity {v n} : Shape (.vecCapacity v) (.capacity n)
  | swap {xs i j ys} : Shape (.sliceSwap xs i j) (.slice ys)
  | box {x r} : Shape (.boxTryNew x) (.allocated r)
  | shared {x r} : Shape (.sharedTryNew x) (.allocated r)
  | clone {x y} : Shape (.sharedClone x) (.cloned y)
  | replace {a x r y} : Shape (.memReplace a x) (.replaced r y)

def Ensures (f : Func) (op : Call α) (r : Reply α) :=
  Shape op r ∧ r.Wf ∧ clauses (exit op r) f.ensures

end Makoto.S1.Heap.Contracts
