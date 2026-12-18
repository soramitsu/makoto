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
    if t.signed then checked loc t (-n) else .error (loc.fault "overflow")
  | .not, .scalar (.flag b) => .ok (.flag (!b))
  | .bitNot, .scalar (.num t n) => .ok (.num t (t.wrap (-n-1)))
  | _,_ => .error (loc.fault "invalid-frame")

private def applyBinary (loc : Site) (op : Binary) (l r : Value) : Except Fault Scalar :=
  match l,r with
  | .scalar (.num t x), .scalar (.num u y) =>
    match op with
    | .shl | .shlWrap | .shr =>
      if u == .u32 then binary loc op t x y else .error (loc.fault "invalid-frame")
    | _ =>
      if t == u then binary loc op t x y else .error (loc.fault "invalid-frame")
  | .scalar (.flag x), .scalar (.flag y) =>
    match op with
    | .eq => .ok (.flag (x == y))
    | .ne => .ok (.flag (x != y))
    | _ => .error (loc.fault "invalid-frame")
  | .variant i x [], .variant j y [] =>
    if i != j then .error (loc.fault "invalid-frame")
    else match op with
    | .eq => .ok (.flag (x == y))
    | .ne => .ok (.flag (x != y))
    | _ => .error (loc.fault "invalid-frame")
  | _,_ => .error (loc.fault "invalid-frame")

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
  | .load p => return ((← need loc (view s p)).value,s)
  | .len p => do
    let xs ← need loc (← need loc (view s p)).value.elems
    return (.num .usize xs.length,s)
  | .record k os => do
    let (xs,t) ← need loc (operands s os)
    return (.record k xs,t)
  | .array os => do
    let (xs,t) ← need loc (operands s os)
    return (.array xs,t)
  | .repeatVal o n => do
    let (v,t) ← need loc (operand s o)
    return (.array (List.replicate n v),t)
  | .some o => do
    let (v,t) ← need loc (operand s o)
    return (.optional (some v),t)
  | .none => return (.optional none,s)
  | .variant k i os => do
    let (xs,t) ← need loc (operands s os)
    return (.variant k i xs,t)
  | .tag p => do
    let k ← need loc (← need loc (view s p)).value.tag
    return (.num .u32 k,s)
  | .unbox o => do
    let (.box x,t) ← need loc (operand s o) | .error (loc.fault "invalid-frame")
    return (x,t)
  | .unpack o => do
    let (.record _ [x],t) ← need loc (operand s o) | .error (loc.fault "invalid-frame")
    return (x,t)

inductive Local where
  | bind (dst : Nat) (rv : Rvalue)
  | assign (p : Place) (src : Operand)
  | bounds (dst : Nat) (o : Operand) (p : Place)
  | variant (p : Place) (k : Nat)
  | range (p : Place) (lo hi : Operand) (l h : Nat)
  | drop (root : Nat)

def execute (loc : Site) (s : Frame) : Local → Except Fault Frame
  | .bind i rv => do
    let (x,t) ← eval loc s rv
    return setSlot t i (some x)
  | .assign p o => do
    let (x,t) ← need loc (operand s o)
    need loc (assign t p x)
  | .bounds dst o p => do
    let (.scalar (.num _ i),t) ← need loc (operand s o) | .error (loc.fault "invalid-frame")
    let xs ← need loc (← need loc (view t p)).value.elems
    if i < 0 ∨ i ≥ (xs.length : Int) then .error (loc.fault "bounds")
    else return setSlot t dst (some (.num .usize i))
  | .variant p k => do
    let tag ← need loc (← need loc (view s p)).value.tag
    if tag != k then .error (loc.fault "variant") else return s
  | .range p lo hi l h => do
    let (.scalar (.num .usize i),t) ← need loc (operand s lo) | .error (loc.fault "invalid-frame")
    let (.scalar (.num .usize j),u) ← need loc (operand t hi) | .error (loc.fault "invalid-frame")
    let xs ← need loc (← need loc (view u p)).value.elems
    if i < 0 ∨ j < i ∨ j > (xs.length : Int) then .error (loc.fault "bounds")
    else return setSlot (setSlot u l (some (.num .usize i))) h (some (.num .usize j))
  | .drop root => do
    let _ ← need loc (s root)
    return setSlot s root none

def instruction (loc : Site) (stmt : Local) : Code Frame Value :=
  .act (.checked fun s => execute loc s stmt)

def returnSlot (loc : Site) (i : Nat) : Code Frame Value :=
  .branch (fun s => (s i).isSome) (.ret fun s => (s i).getD .unit)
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
    operands (fun _ => some v) [.move 0,.copy 0] = none := by rfl

example : execute ⟨8,3⟩ (fun _ => some (.optional none)) (.variant ⟨0,[]⟩ 1) =
    .error ⟨8,3,"variant",1⟩ := by rfl

example : execute ⟨2,3⟩ (fun _ => some (.vector [.unit] 3))
    (.range ⟨0,[]⟩ (.const (.num .usize 1)) (.const (.num .usize 0)) 1 2) =
      .error ⟨2,3,"bounds",1⟩ := by rfl

end Makoto.S1
