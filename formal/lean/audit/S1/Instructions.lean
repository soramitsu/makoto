import Values
import Soundness

namespace Makoto.S1

inductive Unary where
  | neg | not | bitNot

inductive Rvalue where
  | use (x : Operand)
  | coerce (x : Operand)
  | unary (op : Unary) (x : Operand)
  | binary (op : Binary) (lhs rhs : Operand)
  | cast (x : Operand) (to : Ty) (wrapping : Bool)
  | load (p : Place)
  | len (p : Place)
  | record (id : Nat) (args : List Operand)
  | array (args : List Operand)
  | repeatVal (o : Operand) (len : Nat)
  | some (o : Operand)
  | none
  | variant (id index : Nat) (args : List Operand)
  | tag (p : Place)
  | unbox (x : Operand)
  | unpack (x : Operand)

private def need {α : Type} (loc : Site) (x : Option α) : Except Fault α :=
  match x with
  | some v => .ok v
  | none => .error (loc.fault "invalid-frame")

private def unary (loc : Site) (op : Unary) (x : Value) : Except Fault Scalar :=
  match op,x with
  | .neg, .scalar (.num t n) =>
    if t.signed then checked loc t (-n) else .error (loc.fault "invalid-frame")
  | .not, .scalar (.flag b) => .ok (.flag (!b))
  | .bitNot, .scalar (.num t n) => .ok (.num t (t.wrap (-n-1)))
  | _,_ => .error (loc.fault "invalid-frame")

-- Core allows equality of any two Copy values of the same type.
-- Erasure retains tags, payloads and field order. The validator supplies
-- the element type of empty sequences and absent option payloads.
private def comparable : Value → Value → Bool
  | .unit, .unit | .scalar (.flag _), .scalar (.flag _) | .optional _, .optional _ => true
  | .record i _, .record j _ | .variant i _ _, .variant j _ _ => i == j
  | .array xs, .array ys => xs.length == ys.length
  | _, _ => false

private def applyBinary (loc : Site) (op : Binary) (l r : Value) : Except Fault Scalar :=
  match l,r with
  | .scalar (.num t x), .scalar (.num u y) =>
    match op with
    | .shl | .shlWrap | .shr =>
      if u == .u32 then binary loc op t x y else .error (loc.fault "invalid-frame")
    | _ =>
      if t == u then binary loc op t x y else .error (loc.fault "invalid-frame")
  | _,_ =>
    if comparable l r && l.allowed .copy && r.allowed .copy then
      match op with
      | .eq => .ok (.flag (l.same r))
      | .ne => .ok (.flag (!l.same r))
      | _ => .error (loc.fault "invalid-frame")
    else .error (loc.fault "invalid-frame")

def eval (loc : Site) (s : Frame) : Rvalue → Except Fault (Value × Frame)
  | .use o | .coerce o => need loc (operand s o)
  | .unary op o => do
    let (x,t) ← need loc (operand s o)
    return (.scalar (← unary loc op x), t)
  | .binary op a b => do
    let (x,t) ← need loc (operand s a)
    let (y,u) ← need loc (operand t b)
    return (.scalar (← applyBinary loc op x y),u)
  | .cast o ty wrap => do
    let (.scalar (.num _ n),t) ← need loc (operand s o) | .error (loc.fault "invalid-frame")
    if wrap then return (.num ty (ty.wrap n),t)
    return (.scalar (← checked loc ty n),t)
  | .load p => return ((← need loc (readView s p .copy)).value,s)
  | .len p => do
    let xs ← need loc (← need loc (readView s p)).value.elems
    return (.num .usize xs.length,s)
  | .record k os => do
    let (xs,t) ← need loc (operands s os)
    return (.record k xs,t)
  | .array os => do
    let (xs,t) ← need loc (operands s os)
    return (.array xs,t)
  | .repeatVal o n => do
    let (v,t) ← need loc (operand s o)
    if n == 1 || v.allowed .copy then return (.array (List.replicate n v),t)
    else .error (loc.fault "invalid-frame")
  | .some o => do
    let (v,t) ← need loc (operand s o)
    return (.optional (some v),t)
  | .none => return (.optional none,s)
  | .variant k i os => do
    let (xs,t) ← need loc (operands s os)
    return (.variant k i xs,t)
  | .tag p => do
    let k ← need loc (← need loc (readView s p)).value.tag
    return (.num .u32 k,s)
  | .unbox (.move i) => do
    let (.box x,t) ← need loc (operand s (.move i)) | .error (loc.fault "invalid-frame")
    return (x,t)
  | .unpack (.move i) => do
    let (.record _ [x],t) ← need loc (operand s (.move i)) | .error (loc.fault "invalid-frame")
    return (x,t)
  | .unbox _ | .unpack _ => .error (loc.fault "invalid-frame")

theorem eval_binary_copies {loc : Site} {s : Frame} {i j : Nat} {x y : Value}
    (l : operand s (.copy i) = some (x,s)) (r : operand s (.copy j) = some (y,s))
    (op : Binary) :
    eval loc s (.binary op (.copy i) (.copy j)) =
      (do return (.scalar (← applyBinary loc op x y),s)) := by
  simp only [eval,l,need,Bind.bind,Except.bind,r]

inductive Local where
  | bind (dst : Nat) (rv : Rvalue)
  | assign (p : Place) (src : Operand)
  | bounds (dst : Nat) (o : Operand) (p : Place)
  | variant (p : Place) (k : Nat)
  | range (p : Place) (lo hi : Operand) (l h : Nat)
  | drop (p : Place)

def execute (loc : Site) (s : Frame) : Local → Except Fault Frame
  | .bind i rv => do
    let (x,t) ← eval loc s rv
    return setSlot t i (some x)
  | .assign p o => do
    let (x,t) ← need loc (operand s o)
    need loc (assign t p x)
  | .bounds dst o p => do
    let (.scalar (.num .usize i),t) ← need loc (operand s o) | .error (loc.fault "invalid-frame")
    let xs ← need loc (← need loc (readView t p)).value.elems
    if i < 0 ∨ i ≥ (xs.length : Int) then .error (loc.fault "bounds")
    else return setSlot t dst (some (.num .usize i))
  | .variant p k => do
    let tag ← need loc (← need loc (readView s p)).value.tag
    if tag != k then .error (loc.fault "variant") else return s
  | .range p lo hi l h => do
    let (.scalar (.num .usize i),t) ← need loc (operand s lo) | .error (loc.fault "invalid-frame")
    let (.scalar (.num .usize j),u) ← need loc (operand t hi) | .error (loc.fault "invalid-frame")
    let xs ← need loc (← need loc (readView u p)).value.elems
    if l == h then throw (loc.fault "invalid-frame")
    if i < 0 ∨ j < i ∨ j > (xs.length : Int) then .error (loc.fault "bounds")
    else return setSlot (setSlot u l (some (.num .usize i))) h (some (.num .usize j))
  | .drop p => need loc (dropPlace s p)

def instruction (loc : Site) (stmt : Local) : Code Frame Value :=
  .act (.checked fun s => execute loc s stmt)

def returnSlot (loc : Site) (i : Nat) : Code Frame Value :=
  .branch (fun s => (readSlot s i).isSome) (.ret fun s => (readSlot s i).getD .unit)
    (.abort (loc.fault "invalid-frame"))

theorem wp_checked {S V : Type} (p : Program S V) (caller : Nat × S)
    (f : S → Except Fault S) (Q : Post S V) (s : S) :
    wp p caller (.act (.checked f)) Q s ↔ ∃ t, f s = .ok t ∧ Q t .next := by
  rw [wp]
  constructor
  · rintro ⟨⟨t,step⟩,rest⟩
    exact ⟨t,step,rest _ step⟩
  · rintro ⟨t,step,h⟩
    refine ⟨⟨t,step⟩,?_⟩
    intro u step'
    cases Except.ok.inj (step.symm.trans step')
    exact h

theorem wp_instruction (p : Program Frame Value) (caller : Nat × Frame)
    (loc : Site) (stmt : Local) (Q : Post Frame Value) (s : Frame) :
    wp p caller (instruction loc stmt) Q s ↔ ∃ t, execute loc s stmt = .ok t ∧ Q t .next :=
  wp_checked p caller _ Q s

/-- Reading the same moved operand a second time must fail. -/
example (v : Value) :
    operands (fun _ => some v) [.move 0,.copy 0] = none := by
  cases h : operand (fun _ => some v) (.move 0) with
  | none => simp [operands,h]
  | some pair =>
    obtain ⟨x,t⟩ := pair
    have absent := (move_consumes h).1
    have bad : operand t (.copy 0) = none := by simp [operand,readSlot,absent]
    simp [operands,h,bad]

example : execute ⟨8,3⟩ (fun _ => some (.optional none)) (.variant ⟨0,[]⟩ 1) =
    .error ⟨8,3,"variant",1⟩ := by rfl

example : execute ⟨2,3⟩ (fun _ => some (.vector [.unit] 3))
    (.range ⟨0,[]⟩ (.const (.num .usize 1)) (.const (.num .usize 0)) 1 2) =
      .error ⟨2,3,"bounds",1⟩ := by rfl


namespace LocalChecks

private def here : Site := ⟨3,7⟩
private def invalid := here.fault "invalid-frame"
private def frame (x : Value) : Frame := fun i =>
  match i with
  | 0 => some (.record 9 [x, .num .i32 22])
  | 1 => some (.box (.num .u8 13))
  | 2 => some (.shared (.box .unit))
  | 3 => some (.array [.unit])
  | 4 => some (.record 6 [.task 7])
  | _ => none
private def field : Place := ⟨0,[.field 0]⟩
private def before : Frame := frame (.box (.num .u8 0))
private def after := setSlot before 0 (some (.record 9 [.vacant, .num .i32 22]))

-- Dropping a field invalidates reads through the root. Its sibling
-- remains accessible, and replacing the field consumes its source.
example : execute here before (.drop field) = .ok after := rfl
example : execute here after (.drop field) = .error invalid := rfl
example : eval here after (.use (.move 0)) = .error invalid := rfl
example : eval here after (.load ⟨0,[.field 1]⟩) = .ok (.num .i32 22, after) := rfl
example : execute here after (.assign field (.move 1)) =
    .ok (setSlot (setSlot after 1 none) 0 (some (.record 9 [.box (.num .u8 13), .num .i32 22]))) := rfl
example : execute here before (.drop ⟨2,[.deref]⟩) = .error invalid := rfl
example : execute here before (.drop ⟨4,[]⟩) = .error invalid := rfl
example : eval here before (.load field) = .error invalid := rfl
example : eval here before (.unbox (.copy 1)) = .error invalid := rfl
example : eval here before (.unbox (.move 1)) = .ok (.num .u8 13, setSlot before 1 none) := rfl
example : eval here before (.unpack (.copy 4)) = .error invalid := rfl
example : eval here before (.unpack (.move 4)) = .ok (.task 7, setSlot before 4 none) := rfl
example : eval here before (.repeatVal (.move 1) 2) = .error invalid := rfl

-- Width checks and typed operands. An invalid constant cannot be
-- hidden by a wrapping operation.
example : eval here before (.cast (.const (.num .u8 256)) .u8 true) = .error invalid := rfl
example : eval here before (.cast (.const (.num .u128 (2^128 - 1))) .i8 true) =
    .ok (.num .i8 (-1), before) := rfl
example : eval here before (.unary .neg (.const (.num .u32 1))) = .error invalid := rfl
example : eval here before (.binary .shl (.const (.num .u8 1)) (.const (.num .u8 2))) =
    .error invalid := rfl
example : execute here before (.bounds 6 (.const (.num .u8 0)) ⟨3,[]⟩) = .error invalid := rfl
example : execute here before (.range ⟨3,[]⟩ (.const (.num .usize 0)) (.const (.num .usize 1)) 6 6) =
    .error invalid := rfl

private def aggregate (k : Int) : Value :=
  .array [.optional (some (.variant 3 0 [.record 2 [.num .u32 k]])), .optional none]
private def both (k : Int) : Frame := fun i => some (if i == 0 then aggregate 3 else aggregate k)

example : eval here (both 3) (.binary .eq (.copy 0) (.copy 1)) =
    .ok (.scalar (.flag true), both 3) := rfl
example : eval here (both 4) (.binary .ne (.copy 0) (.copy 1)) =
    .ok (.scalar (.flag true), both 4) := rfl

end LocalChecks

end Makoto.S1
