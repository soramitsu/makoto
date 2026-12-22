import DataStore
import RawPackage

/-! A deterministic data interpreter for ordinary value slots. Unknown
    operations and invalid accesses have no successful interpretation. -/
namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000

inductive Failure where | invalid | bounds | overflow | limit | trapped
  deriving Repr, DecidableEq

abbrev X := Except Failure

def must {α : Type} : Option α → X α
  | some x => .ok x
  | none => .error .invalid

def require (ok : Bool) (why := Failure.invalid) : X Unit :=
  if ok then .ok () else .error why

def constant : ConstVal → Option Value
  | .Int n t => do
    let i ← n.toInt?
    guard (inRange t i)
    return number i t
  | .Bool b => some (bit b)
  | .Unit => some unit
  | _ => none

def readOperand (s : Store) : Operand → Option (Value × Store)
  | .Const k => return (← constant k,s)
  | .Copy i => do
    let v ← load s ⟨i,[]⟩
    guard v.owners.isEmpty
    return (v,s)
  | .Move i => do
    let v ← load s ⟨i,[]⟩
    guard (!v.owners.isEmpty)
    return (v,← s.replace i empty)

def readAll : Store → List Operand → Option (List Value × Store)
  | s,[] => some ([],s)
  | s,x::xs => do
    let (v,t) ← readOperand s x
    let (vs,u) ← readAll t xs
    return (v::vs,u)

def numberOp (t : IntTy) (x : Int) : X Value :=
  if inRange t x then .ok (number x t) else .error .overflow

def binary (op : BinOp) (x y : Value) : X Value := do
  let .node (.number i t) [] := x | throw .invalid
  let .node (.number j u) [] := y | throw .invalid
  require (decide (t = u))
  match op with
  | .Add => numberOp t (i+j)
  | .Sub => numberOp t (i-j)
  | .Mul => numberOp t (i*j)
  | .Lt => return bit (decide (i < j))
  | .Le => return bit (decide (i ≤ j))
  | .Gt => return bit (decide (i > j))
  | .Ge => return bit (decide (i ≥ j))
  | .Eq => return bit (decide (i = j))
  | .Ne => return bit (decide (i ≠ j))
  | _ => throw .invalid

def compute (s : Store) : Rvalue → X (Value × Store)
  | .Use o => must (readOperand s o)
  | .Binary op left right => do
    let (x,t) ← must (readOperand s left)
    let (y,u) ← must (readOperand t right)
    return (← binary op x y,u)
  | .Load q => do
    let x ← must (load s q)
    require x.owners.isEmpty
    return (x,s)
  | .Len q => do
    let .node .array xs ← must (load s q) | throw .invalid
    return (number xs.length .Usize,s)
  | .Struct id fields => do
    let (vs,t) ← must (readAll s fields)
    return (.node (.record id) vs,t)
  | .Array elems => do
    let (vs,t) ← must (readAll s elems)
    return (.node .array vs,t)
  | .Unbox (.Move i) => do
    let (.node (.box ticket) [v],t) ← must (readOperand s (.Move i)) | throw .invalid
    return (v,{t with retired := ticket :: t.retired})
  | _ => .error .invalid

structure Change where
  data : Store
  decision : Bool := false
  result : Option Value := none

def branch (s : Store) (cond : Operand) : X Change := do
  let (.node (.bit b) [],t) ← must (readOperand s cond) | throw .invalid
  return ⟨t,b,none⟩

def perform (f : Func) (s : Store) : StmtKind → X Change
  | .Let dst rv => do
    let (v,t) ← compute s rv
    let u ← must (assign t ⟨dst,[]⟩ v)
    return {data := u}
  | .Assign q o => do
    let root ← must f.locals[q.localId]?
    require (root.isMutable && decide (q.localId ≥ f.params.length))
    let (v,t) ← must (readOperand s o)
    return {data := ← must (assign t q v)}
  | .Drop q => return {data := ← must (dropAt s q)}
  | .BoundsCheck dst operand q => do
    let temp ← must f.locals[dst]?
    let .Temp _ := temp.origin | throw .invalid
    require (!temp.isMutable)
    let (.node (.number i .Usize) [],t) ← must (readOperand s operand) | throw .invalid
    let some (_,path,.node .array xs) := locate t q | throw .invalid
    require (decide (0 ≤ i ∧ i < xs.length)) .bounds
    let u ← must (assign t ⟨dst,[]⟩ (number i .Usize))
    let recd := Ticket.mk q.localId path dst xs.length i.toNat
    return {data := {u with tickets := recd :: u.tickets}}
  | .If c _ _ => branch s c
  | .While .. | .Break .. | .Continue .. => .ok {data := s}
  | .Return arg => do
    let (v,t) ← match arg with
      | none => pure (unit,s)
      | some x => must (readOperand s x)
    return ⟨t,false,some v⟩
  | .Unreachable => throw .trapped
  | _ => throw .invalid

def effect (f : Func) (s : Store) : Spine Window → X Change
  | .block w :: _ => match w.body[w.pc]? with
    | some stmt => perform f s stmt.kind
    | none => .ok {data := s}
  | .loop l .head _ :: _ => branch s l.cond
  | .loop .. :: _ => .ok {data := s}
  | [] => throw .invalid

theorem move {s t : Store} {v : Value} {i : Nat}
    (ok : readOperand s (.Move i) = some (v,t)) :
    load s ⟨i,[]⟩ = some v ∧ v.owners ≠ [] ∧ t.locals[i]? = some empty ∧
      ∀ j, j ≠ i → t.locals[j]? = s.locals[j]? := by
  simp only [readOperand,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨v,found,_,nonempty,_,⟨_,inside,rfl⟩,rfl,rfl⟩ := ok
  have pos : i < s.locals.length := by simpa [guard] using inside
  refine ⟨found,by simpa [guard] using nonempty,by simp [pos],?_⟩
  intro j ne
  simp [Ne.symm ne]

theorem truth {s : Store} {c : Operand} {d : Change} (ok : branch s c = .ok d) :
    readOperand s c = some (bit d.decision,d.data) ∧ d.result = none := by
  unfold branch must at ok
  split at ok <;> try contradiction
  rename_i pair found
  obtain ⟨⟨tag,cs⟩,t⟩ := pair
  cases tag <;> cases cs <;> try contradiction
  cases ok
  exact ⟨found,rfl⟩

#print axioms move
#print axioms truth
end Makoto.S1.Raw.Data
