import LoanMachineDispatch

/-! Recognize the merged program. The non-scalar procedures keep their
original indices. For scalar code retain local types, mutability, contract
syntax, arithmetic, control flow and every statement site after stripping
source spans/origins and undoing one inserted parameter. Only the two
designated dispatch calls are factored out. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
set_option autoImplicit false
set_option maxHeartbeats 12000000

def blank : Schema.Span := ⟨0,0,0⟩

/-- No operand, place or assertion in the scalar projection can refer to
the borrowed formal. Refuse slot one instead of aliasing it with zero. -/
def localId (mixed : Bool) (i : Nat) : Option Nat :=
  if !mixed || i == 0 then some i else if i == 1 then none else some (i-1)

def spec (mixed : Bool) : Nat → Schema.Spec → Option Schema.Spec
  | 0,_ => none
  | n+1,e => do
    let k ← match e.kind with
      | .Local i => do pure (Schema.SpecKind.Local (← localId mixed i))
      | .Lift a => do pure (.Lift (← spec mixed n a))
      | .Binary op a b => do pure (.Binary op (← spec mixed n a) (← spec mixed n b))
      | .Result => pure .Result
      | .Int x => pure (.Int x)
      | _ => none
    return ⟨k,e.ty,blank⟩

def clause (mixed : Bool) (c : Schema.Clause) : Option Schema.Clause := do
  return ⟨← spec mixed 32 c.prop,c.origin,blank⟩

def arg (mixed : Bool) : Schema.Operand → Option Schema.Operand
  | .Copy i => return .Copy (← localId mixed i)
  | .Const c => some (.Const c)
  | .Move _ => none

def rhs (mixed : Bool) : Schema.Rvalue → Option Schema.Rvalue
  | .Use x => return .Use (← arg mixed x)
  | .Binary op x y => return .Binary op (← arg mixed x) (← arg mixed y)
  | _ => none

def instruction (mixed : Bool) : Nat → Schema.Stmt → Option Schema.Stmt
  | 0,_ => none
  | n+1,s => do
    let k ← match s.kind with
      | .Let i e => do pure (Schema.StmtKind.Let (← localId mixed i) (← rhs mixed e))
      | .Assign ⟨i,[]⟩ x => do pure (.Assign ⟨← localId mixed i,[]⟩ (← arg mixed x))
      | .Call (some i) (.Fn 10) [.Value x,.Mut ⟨1,[]⟩] [] => do
        guard mixed
        pure (.Call (some (← localId mixed i)) (.Fn 6) [.Value (← arg mixed x)] [])
      | .Call (some i) (.Fn 6) [.Value x] [] => do
        guard (!mixed)
        pure (.Call (some i) (.Fn 6) [.Value (← arg mixed x)] [])
      | .While head c inv dec body unroll => do
        pure (.While (← head.mapM (instruction mixed n)) (← arg mixed c)
          (← inv.mapM (clause mixed)) (← dec.mapM (spec mixed 32))
          (← body.mapM (instruction mixed n)) unroll)
      | .Return (some x) => do pure (.Return (some (← arg mixed x)))
      | _ => none
    return ⟨k,s.site,blank⟩

def localDecl (l : Schema.LocalDecl) : Schema.LocalDecl := {l with span := blank,origin := .Temp 0}

def remove (mixed count : Bool) (body : List Schema.Stmt) : Option (List Schema.Stmt) :=
  match mixed,count,body with
  | false,_,_ => some body
  | true,true,[a,b,w,⟨.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [],8,_⟩,
                ⟨.Return (some x),9,pos⟩] =>
    some [a,b,w,⟨.Return (some x),8,pos⟩]
  | true,false,[⟨.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [],0,_⟩,⟨op,1,site⟩,
                ⟨.Return (some x),2,pos⟩] =>
    some [⟨op,0,site⟩,⟨.Return (some x),1,pos⟩]
  | _,_,_ => none

def normalize (mixed count : Bool) (f : Schema.Func) : Option Schema.Func := do
  guard (f.contractCases.isEmpty && f.decreases.isEmpty && f.traitContract.isNone &&
    f.effects.isEmpty && f.intrinsic.isNone && !f.mayDiverge && !f.locals.any (·.ghost))
  let locals ← match mixed,f.params,f.locals with
    | false,[⟨0,.Value⟩],ls => some ls
    | true,[⟨0,.Value⟩,⟨1,.RefMut⟩],x :: ⟨_,.Array (.Struct 1) 2,false,false,_⟩ :: ls => some (x::ls)
    | _,_,_ => none
  let code ← remove mixed count (← f.body)
  return { f with
    params := [⟨0,.Value⟩], locals := locals.map localDecl, span := blank,
    requires := ← f.requires.mapM (clause mixed), ensures := ← f.ensures.mapM (clause mixed),
    body := some (← code.mapM (instruction mixed 16)) }

def scalar (mixed : Bool) (p : Schema.Program) : Option (Schema.Func × Schema.Func) := do
  let i := if mixed then 9 else 5
  let f ← p.fns[i]?
  let g ← p.fns[i+1]?
  return (← normalize mixed true f,← normalize mixed false g)

/-- Those two procedures occupy slots 9 and 10. The borrower graph is
read from 0–8 and the original empty main. Calls in the borrowed fragment
must resolve to that certified graph, including exact plans and sites. -/
def graph (p : Schema.Program) : Option Sequence.Graph := do
  guard (p.entry == some 11 && p.fns.length == 12)
  Sequence.graph {p with fns := p.fns.take 9 ++ p.fns.drop 11, entry := some 9}

def dispatch : Mixed.Plan := ⟨8,none,[],[⟨0,⟨1,[]⟩,true,false⟩],[]⟩
def loopCall : Mixed.Plan := ⟨10,some 5,[(0,.copy 2)],[⟨1,⟨1,[]⟩,true,false⟩],[]⟩

def sites (p : Schema.Program) : Option (Mixed.Plan × Mixed.Plan × Mixed.Plan) := do
  let [_,_,⟨.While _ _ _ _ (inner :: _) _,_,_⟩,outer,_] := (← (← p.fns[9]?).body) | none
  let before :: _ := (← (← p.fns[10]?).body) | none
  return (← Mixed.atCall p inner,← Mixed.atCall p outer,← Mixed.atCall p before)

structure Corresponds (m p : Schema.Program) : Prop where
  loans : graph m = some (Sequence.Demo.series 1)
  calls : sites m = some (loopCall,dispatch,dispatch)
  scalarPart : ∃ fg, scalar true m = some fg ∧ scalar false p = some fg

/-- Scalar reads and writes cannot alias the removed array slot. A
changed borrow or an unexpected dispatch target fails recognition. -/
theorem refusals (n : Nat) :
    localId true 1 = none ∧
    instruction true (n+1) ⟨.Assign ⟨1,[]⟩ (.Copy 2),5,blank⟩ = none ∧
    instruction true (n+1) ⟨.Let 2 (.Use (.Copy 1)),0,blank⟩ = none ∧
    instruction true (n+1) ⟨.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Shared ⟨1,[]⟩] [],4,blank⟩ = none ∧
    instruction true (n+1) ⟨.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨2,[]⟩] [],4,blank⟩ = none ∧
    remove true false [⟨.Call none (.Fn 7) [.Mut ⟨1,[]⟩] [],0,blank⟩,
      ⟨.Let 2 (.Use (.Copy 0)),1,blank⟩,⟨.Return (some (.Copy 2)),2,blank⟩] = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms refusals
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
