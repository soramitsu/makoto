import CounterGoalSyntax

/-! Source names, current values, temporary numbers and field paths
    come from decoded Core. The state tracks the next SSA version even
    across control paths whose local facts will subsequently be dropped. -/
namespace Makoto.S1.Counter.Goals
open NativeProof EvidenceSource
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

structure Cursor where
  ctx : Scope := {}
  current : Nat → Option Term := fun _ => none
  fresh : Nat → Nat := fun _ => 0
  alias : Nat → Bool := fun _ => false
  prior : List String := []

structure Fn where
  p : Schema.Program
  f : Schema.Func

def Fn.ty (d : Fn) (i : Nat) := (d.f.locals[i]?).map Schema.LocalDecl.ty
def Fn.layout (d : Fn) (i : Nat) : Option ShapeOf := (d.ty i).bind (shape d.p 16)
def Fn.goal (d : Fn) (s : Cursor) (site : Nat) (cls : String) (ordinal : Nat)
    (claim : Term) (sel : Selector := .direct) (prepared := false) : Goal :=
  ⟨Bridge.fullName d.f,site,cls,ordinal,s.ctx,claim,sel,prepared⟩

def Fn.name (d : Fn) (i v : Nat) : Option String := do
  match (← d.f.locals[i]?).origin with
  | .Source n 0 =>
    guard (Aggregate.identifier n)
    return "x" ++ toString v ++ "_" ++ n
  | .Temp k => return "t" ++ toString k ++ "_" ++ toString v
  | _ => none

def Cursor.assume (s : Cursor) (x : Term) : Cursor := {s with ctx := s.ctx.assume x}

def Cursor.bind (s : Cursor) (name : String) (ty : ShapeOf)
    (source : Option Term) (wf : Bool) : Cursor × Term :=
  let (ctx,t) := s.ctx.bind name ty
  let ctx := match source with | none => ctx | some x => ctx.assume (equal t x)
  ({s with ctx := if wf then ctx.well ty t else ctx},t)

def Cursor.define (s : Cursor) (d : Fn) (i : Nat) (value : Option Term := none)
    (wf : Bool := true) (alias : Bool := false) : Option (Cursor × Term) := do
  let (next,v) := s.bind (← d.name i (s.fresh i)) (← d.layout i) value wf
  return ({next with
    current := fun j => if j = i then some v else s.current j
    fresh := fun j => if j = i then s.fresh j + 1 else s.fresh j
    alias := fun j => if j = i then alias else s.alias j},v)

def Cursor.term (s : Cursor) : Schema.Operand → Option Term
  | .Copy i => s.current i
  | .Const (.Int n _) => (Aggregate.number n).map num
  | _ => none

def field (d : Fn) (ty : Schema.Ty) (i : Nat) : Option (String × Schema.Ty) := do
  let .Struct k := ty | none
  let .Struct r ← d.p.types[k]? | none
  let f ← r.fields[i]?
  return ("f_" ++ f.name,f.ty)

def descend (d : Fn) (s : Cursor) : Schema.Ty → Term → List Schema.Proj → Option Term
  | _,x,[] => some x
  | ty,x,.Field i::rest => do
    let (name,t) ← field d ty i
    descend d s t (project x name) rest
  | _,x,[.Index i] => return get x (← s.current i)
  | _,x,[.Range i j] => return app "Makoto.V2.list_slice" [x,← s.current i,← s.current j]
  | _,_,_ => none

def Cursor.read (s : Cursor) (d : Fn) (q : Schema.Place) : Option Term := do
  descend d s (← d.ty q.localId) (← s.current q.localId) q.proj

def change (d : Fn) (s : Cursor) (y : Term) : Schema.Ty → Term → List Schema.Proj → Option Term
  | _,_,[] => some y
  | ty,x,.Field i::rest => do
    let (name,t) ← field d ty i
    return update x name (← change d s y t (project x name) rest)
  | _,x,[.Index i] => return app "Makoto.Seq.update" [x,← s.current i,y]
  | _,_,_ => none

def Cursor.replace (s : Cursor) (d : Fn) (q : Schema.Place) (y : Term) : Option Cursor := do
  let i := q.localId
  let z ← change d s y (← d.ty i) (← s.current i) q.proj
  return (← s.define d i (some z)).1

def op : Schema.SpecBinOp → Option (Term → Term → Term)
  | .Add => some add
  | .Sub => some sub
  | .Gt => some gt
  | .Eq => some equal
  | _ => none

def spec (locals : Nat → Option Term) (result : Option Term) : Nat → Schema.Spec → Option Term
  | 0,_ => none
  | k+1,e => do
    match e.kind with
    | .Local i => locals i
    | .Result => result
    | .Lift a | .View a => spec locals result k a
    | .Int x => (Aggregate.number x).map num
    | .SeqLen a => return size (← spec locals result k a)
    | .Binary f a b =>
      return (← op f) (← spec locals result k a) (← spec locals result k b)
    | _ => none

def Cursor.formula (s : Cursor) := spec s.current none 32

def enter (d : Fn) : Option Cursor := do
  let start ← d.f.params.foldlM (fun (s : Cursor) q => do
    return (← s.define d q.localId).1) ({} : Cursor)
  d.f.requires.foldlM (fun (s : Cursor) clause => do
    return s.assume (← s.formula clause.prop)) start

theorem current {d : Fn} {s t : Cursor} {i : Nat} {x : Option Term}
    {wf alias : Bool} {v : Term}
    (ok : s.define d i x wf alias = some (t,v)) :
    t.current i = some v ∧ t.fresh i = s.fresh i + 1 ∧ t.alias i = alias ∧
      ∀ j, j ≠ i → t.current j = s.current j ∧ t.fresh j = s.fresh j := by
  simp only [Cursor.define,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,rfl,rfl⟩ := ok
  simp
  intro j ne
  simp [ne]

#print axioms current
end Makoto.S1.Counter.Goals
