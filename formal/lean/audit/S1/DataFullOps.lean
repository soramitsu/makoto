import DataFullArith
import DataFullStore
import DataFullDrive
import RawPackage

/-! Every ordinary Core value operation, payload binding in `Switch`, and
    each statement whose effect stays inside one frame. Calls, loans, ghosts
    and tasks are ill-formed here. They never succeed silently. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

def must {α : Type} : Option α → X α
  | some x => .ok x
  | none => .error .invalid

def require (ok : Bool) (why := Fault.invalid) : X Unit :=
  if ok then .ok () else .error why

def constant : ConstVal → Option Value
  | .Int n t => do
    let i ← n.toInt?
    guard (Data.inRange t i)
    return number i t
  | .Bool b => some (bit b)
  | .Unit => some unit
  | .Bytes _ => none

/-- A move empties its slot. It also accepts an affine value which owns
    nothing at this moment, such as an empty `Option` of a box. -/
def readOperand (s : Store) : Operand → Option (Value × Store)
  | .Const k => return (← constant k,s)
  | .Copy i => do
    let v ← load s ⟨i,[]⟩
    guard v.owners.isEmpty
    return (v,s)
  | .Move i => do
    let v ← load s ⟨i,[]⟩
    return (v,← s.replace i empty)

def readAll : Store → List Operand → Option (List Value × Store)
  | s,[] => some ([],s)
  | s,x::xs => do
    let (v,t) ← readOperand s x
    let (vs,u) ← readAll t xs
    return (v::vs,u)

/-- Whether two labels can belong to values of one type. -/
def kin : Kind → Kind → Bool
  | .unit,.unit | .bit _,.bit _ | .array,.array => true
  | .none,.none | .none,.some | .some,.none | .some,.some => true
  | .number _ t,.number _ u => decide (t = u)
  | .record i,.record j => decide (i = j)
  | .variant i _,.variant j _ => decide (i = j)
  | _,_ => false

def ordered (op : BinOp) (i j : Int) : Option Bool :=
  match op with
  | .Lt => some (decide (i < j))
  | .Le => some (decide (i ≤ j))
  | .Gt => some (decide (i > j))
  | .Ge => some (decide (i ≥ j))
  | _ => none

/-- Equality is structural on values which own nothing. A shift count has
    type `u32`. Every other operator takes two operands of one type. -/
def binary (op : BinOp) (x y : Value) : X Value :=
  if op = .Eq ∨ op = .Ne then do
    require (kin x.kind y.kind && x.owners.isEmpty && y.owners.isEmpty)
    return bit (if op = .Eq then same x y else !same x y)
  else do
    let .node (.number i t) [] := x | .error .invalid
    let .node (.number j u) [] := y | .error .invalid
    require (decide (u = if shifts op then IntTy.U32 else t))
    match ordered op i j with
    | some b => return bit b
    | none => return number (← arith (Data.signed t) (Data.bits t) op i j) t

def unary (op : UnOp) : Value → X Value
  | .node (.bit b) [] => if op = .Not then .ok (bit !b) else .error .invalid
  | .node (.number n t) [] =>
    match op with
    | .Neg => if Data.signed t then do return number (← exact true (Data.bits t) (-n)) t
      else .error .invalid
    | .BitNot => .ok (number (complement (Data.signed t) (Data.bits t) n) t)
    | .Not => .error .invalid
  | _ => .error .invalid

def compute (s : Store) : Rvalue → X (Value × Store)
  | .Use o | .Coerce o => must (readOperand s o)
  | .Unary op o => do
    let (x,t) ← must (readOperand s o)
    return (← unary op x,t)
  | .Binary op left right => do
    let (x,t) ← must (readOperand s left)
    let (y,u) ← must (readOperand t right)
    return (← binary op x y,u)
  | .Cast o ty wrapping => do
    let (.node (.number n _) [],t) ← must (readOperand s o) | .error .invalid
    return (number (← convert wrapping (Data.signed ty) (Data.bits ty) n) ty,t)
  | .Load q => do
    let x ← must (load s q)
    require x.owners.isEmpty
    return (x,s)
  | .Len q => do
    let w ← must (rowAt s q)
    return (number (w.hi-w.lo : Nat) .Usize,s)
  | .Struct id fields => do
    let (vs,t) ← must (readAll s fields)
    return (.node (.record id) vs,t)
  | .Array elems => do
    let (vs,t) ← must (readAll s elems)
    return (.node .array vs,t)
  | .Repeat elem len => do
    let (x,t) ← must (readOperand s elem)
    require (x.owners.isEmpty || len == 1)
    return (.node .array (List.replicate len x),t)
  | .Some o => do
    let (x,t) ← must (readOperand s o)
    return (.node .some [x],t)
  | .None => .ok (.node .none [],s)
  | .Variant ty index fields => do
    let (vs,t) ← must (readAll s fields)
    return (.node (.variant ty index) vs,t)
  | .Tag q => do
    let (_,_,x) ← must (locate s q)
    return (number (← must (tagOf x)) .U32,s)
  | .Unbox o => do
    let .Move _ := o | .error .invalid
    let (.node (.box ticket) [v],t) ← must (readOperand s o) | .error .invalid
    return (v,{t with retired := ticket :: t.retired})
  | .Unpack o => do
    let .Move _ := o | .error .invalid
    let (.node (.record _) [v],t) ← must (readOperand s o) | .error .invalid
    return (v,t)

/-- Whether a pattern accepts a value. Integer literals compare exactly. -/
def accepts : Pattern → Value → Bool
  | .Wildcard,_ => true
  | .Some _,.node .some [_] => true
  | .None,.node .none [] => true
  | .Variant k,.node (.variant _ j) _ => decide (j = k)
  | .Bool b,.node (.bit c) [] => decide (b = c)
  | .Int n,.node (.number i _) [] => decide (n.toInt? = some i)
  | .Bind k _,v => decide (tagOf v = some k)
  | _,_ => false

abbrev Part := Option Nat × Value

/-- The scrutinee split into the parts that a pattern names. A part without
    a local is dropped. -/
def parts : Pattern → Value → Option (List Part)
  | .Some b,.node _ [x] => some [(b,x)]
  | .Bind _ binds,.node _ xs => if xs.length = binds.length then some (binds.zip xs) else none
  | _,v => some [(none,v)]

/-- The first accepting arm in source order. -/
def pick : List Pattern → Value → Nat → Option (Nat × List Part)
  | [],_,_ => none
  | p::ps,v,i => if accepts p v then (parts p v).map (i,·) else pick ps v (i+1)

def lost (xs : List Part) : List Nat :=
  xs.flatMap fun (b,x) => if b.isNone then x.owners else []

def bindAll (s : Store) : List Part → Option Store
  | [] => some s
  | (none,_)::xs => bindAll s xs
  | (some l,x)::xs => do bindAll (← assign s ⟨l,[]⟩ x) xs

abbrev Change := Reply Store Value

/-- The destination of a check is an immutable temporary. -/
def checked (f : Func) (l : Nat) : Bool :=
  match f.locals[l]? with
  | some d => !d.isMutable && match d.origin with | .Temp _ => true | _ => false
  | none => false

/-- The records of a check: the local, and the value that it now holds. No
    place goes through a range, so a check of a range leaves no record. -/
def records (q : Place) (w : Row) (ds : List (Nat × Nat)) : List Ticket :=
  if (cut q.proj).isNone then ds.map fun e => Data.Ticket.mk q.localId w.path e.1 w.elems.length e.2 else []

/-- Two checked ends of a range of a place. -/
def measure (f : Func) (s : Store) (q : Place) (lo hi : Operand) (a b : Nat) : X Change := do
  require (checked f a && checked f b && a != b)
  let (.node (.number i .Usize) [],t) ← must (readOperand s lo) | .error .invalid
  let (.node (.number j .Usize) [],u) ← must (readOperand t hi) | .error .invalid
  let w ← must (rowAt u q)
  require (decide (0 ≤ i ∧ i ≤ j ∧ j ≤ (w.hi-w.lo : Nat))) .bounds
  let v ← must (assign u ⟨a,[]⟩ (number i .Usize))
  let r ← must (assign v ⟨b,[]⟩ (number j .Usize))
  return {data := {r with tickets := records q w [(a,i.toNat),(b,j.toNat)] ++ r.tickets}}

def branch (s : Store) (cond : Operand) : X Change := do
  let (.node (.bit b) [],t) ← must (readOperand s cond) | .error .invalid
  return {data := t, advice := {condition := b}}

def select (s : Store) (scrutinee : Operand) (ps : List Pattern) : X Change := do
  let (v,t) ← must (readOperand s scrutinee)
  let (i,xs) ← must (pick ps v 0)
  let u ← must (bindAll {t with retired := lost xs ++ t.retired} xs)
  return {data := u, advice := {arm := i}}

def perform (f : Func) (s : Store) : StmtKind → X Change
  | .Let dst rv => do
    let (v,t) ← compute s rv
    return {data := ← must (assign t ⟨dst,[]⟩ v)}
  | .Assign q o => do
    let root ← must f.locals[q.localId]?
    require (root.isMutable && decide (q.localId ≥ f.params.length))
    let (v,t) ← must (readOperand s o)
    return {data := ← must (assign t q v)}
  | .Drop q => return {data := ← must (dropAt s q)}
  | .BoundsCheck dst operand q => do
    require (checked f dst)
    let (.node (.number i .Usize) [],t) ← must (readOperand s operand) | .error .invalid
    let w ← must (rowAt t q)
    require (decide (0 ≤ i ∧ i < (w.hi-w.lo : Nat))) .bounds
    let u ← must (assign t ⟨dst,[]⟩ (number i .Usize))
    return {data := {u with tickets := records q w [(dst,i.toNat)] ++ u.tickets}}
  | .RangeCheck q lo hi a b => measure f s q lo hi a b
  | .VariantCheck q k => do
    let (_,_,x) ← must (locate s q)
    let j ← must (tagOf x)
    require (decide (j = k)) .variant
    return {data := s}
  | .If c _ _ => branch s c
  | .Switch c arms => select s c (arms.map (·.pattern))
  | .While .. | .Break .. | .Continue .. | .Ghost .. => .ok {data := s}
  | .Return arg => do
    let (v,t) ← match arg with
      | none => pure (unit,s)
      | some x => must (readOperand s x)
    return {data := t, result := some v}
  | .Unreachable => .error .unreachable
  | .Call .. | .Spawn .. | .WithLock .. => .error .invalid

/-- A return consumes every local. The returned value may carry boxes. -/
def finish (p : Program) (f : Func) (t : Store) (v : Value) : Bool :=
  t.ids.isEmpty && v.live && fits p false 64 f.ret v

def engine : Engine Store Value Fault where
  perform _ := perform
  branch := branch
  shape := typed
  finish := finish
  owned := Store.ids
  gone := Store.retired
  held := Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

variable {α β : Type} {e : Fault}

theorem bindOk {x : X α} {f : α → X β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind,Except.bind]

theorem bindError {x : X α} {f : α → X β} :
    x >>= f = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [bind,Except.bind]

theorem mustOk {x : Option α} {a : α} : must x = .ok a ↔ x = some a := by
  cases x <;> simp [must]

theorem mustError {x : Option α} : must x = .error e ↔ x = none ∧ e = .invalid := by
  cases x <;> simp [must,eq_comm]

theorem pureOk {a b : α} : (pure a : X α) = .ok b ↔ a = b := by
  simp [pure,Except.pure]

theorem pureError {a : α} : (pure a : X α) = .error e ↔ False := by
  simp [pure,Except.pure]

theorem reqOk {b : Bool} {w : Fault} {u : Unit} : require b w = .ok u ↔ b = true := by
  cases b <;> simp [require]

theorem reqError {b : Bool} {w : Fault} : require b w = .error e ↔ b = false ∧ e = w := by
  cases b <;> simp [require,eq_comm]

#print axioms bindOk
#print axioms bindError
end Makoto.S1.Raw.Full
