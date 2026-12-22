import CoreVC

/-! Ordered rules-2 obligation syntax. Versions are allocated across both
arms, while raw variables are indexed inside the current binder list.
The goal before a checked store cannot see that store's equation or bound. -/
namespace Makoto.S1.CoreVC
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def emitExpr (p : Path) (r : Option Term) : Expr → Option Term
  | .localVar i => p.vars i
  | .result => r
  | .lit x => some (.int x)
  | .flag b => some (.bool b)
  | .bin op a b => return opTerm op (← emitExpr p r a) (← emitExpr p r b)
  | .conj a b => return .and (← emitExpr p r a) (← emitExpr p r b)
  | .decide a => return .decide (← emitExpr p r a)
  | .neg a => return .neg (← emitExpr p r a)

def bound (k : Schema.IntTy) (v : Term) : Term :=
  .and (.le (.int (lo k)) v) (.le v (.int (hi k)))

/-- Only slots are needed by the shared join engine. The body, arithmetic
and contracts are read directly from the original Schema function. -/
def layout (f : Schema.Func) : Proc :=
  let slots := f.locals.map fun d => Slot.mk (sourceOrigin d) (scalar d.ty == some .flag)
  ⟨fullName f,slots,f.params.length,[],[],.skip,none⟩

def push (p : Cursor) (i : Nat) (name : String) (k : Scalar) (x : Option Term) : Cursor :=
  let v := Term.var p.path.decls.length
  let d : String × Carrier := (name,if k.bit then .bool else .int)
  let decls := p.path.decls ++ [d]
  let vars := fun j => if j = i then some v else p.path.vars j
  let facts := p.path.facts ++ (x.map (Term.eq v)).toList ++
    match k with | .num ty => [bound ty v] | .flag => []
  let version := fun j => if j = i then p.supply.version i + 1 else p.supply.version j
  ⟨{vars,decls,facts},{p.supply with version,allocated := d :: p.supply.allocated}⟩

def declare (f : Schema.Func) (p : Cursor) (i : Nat) (k : Scalar) (x : Option Term) :
    Option Cursor := do
  let localDecl ← f.locals[i]?
  guard (slot f i == some k)
  return push p i (spelling (p.supply.version i) (sourceOrigin localDecl)) k x

def goal (f : Schema.Func) (site : Nat) (p : Path) (label : String) (term : Term)
    (ordinal : Nat := 1) : Goal :=
  let id := fullName f ++ "#s" ++ toString site ++ "." ++ label ++ "." ++ toString ordinal
  ⟨id,label,p.decls,p.facts,term⟩

structure Report where
  out : Cursor
  goals : List Goal

abbrev Compiler := List Schema.Stmt → Cursor → Option Report

def emitAction (f : Schema.Func) (site : Nat) (nested : Compiler) (p : Cursor) :
    Action → Option Report
  | .write i k e checked fresh => do
    guard (f.params.length ≤ i && (p.path.vars i).isNone == fresh)
    let v ← emitExpr p.path none e
    let goals ← if checked then do
      let .num ty := k | none
      pure [goal f site p.path "overflow" (bound ty v)]
    else do
      guard (plain f k e)
      pure []
    let q ← declare f p i k (some v)
    return ⟨q,goals⟩
  | .check e => do
    let v ← emitExpr p.path none e
    return ⟨p.learn [v],[goal f site p.path "assert" v]⟩
  | .branch e a b => do
    guard (plain f .flag e)
    let v ← emitExpr p.path none e
    let yes := Term.eq v (.bool true)
    let no := Term.eq v (.bool false)
    let l ← nested a (p.learn [yes])
    let r ← nested b ⟨(p.learn [no]).path,l.out.supply⟩
    let out ← merge (layout f) p.path yes no l.out r.out
    return ⟨out,l.goals ++ r.goals⟩

def generate (f : Schema.Func) : Nat → Compiler
  | 0,_,_ => none
  | _+1,[],p => some ⟨p,[]⟩
  | n+1,a :: rest,p => do
    let op ← action f a.kind
    let first ← emitAction f a.site (generate f n) p op
    let later ← generate f n rest first.out
    return ⟨later.out,first.goals ++ later.goals⟩

def params (f : Schema.Func) (p : Cursor) : List Nat → Option Cursor
  | [] => some p
  | i :: rest => do
    let k ← slot f i
    let q ← declare f p i k none
    params f q rest

def posts (f : Schema.Func) (site : Nat) (p : Path) (v : Term) :
    Nat → List Expr → Option (List Goal)
  | _,[] => some []
  | n,q :: qs => do
    let t ← emitExpr p (some v) q
    return goal f site p "postcondition" t n :: (← posts f site p v (n+1) qs)

def procedure (f : Schema.Func) (n : Nat) : Option (List Goal) := do
  let b ← body f
  guard (plain f b.ret b.result)
  let p ← params f {} (List.range f.params.length)
  let qs ← b.pre.mapM (emitExpr p.path none)
  let q ← generate f n b.stmts (p.learn qs)
  let v ← emitExpr q.out.path none b.result
  let last ← posts f b.last q.out.path v 1 b.post
  return q.goals ++ last

end Makoto.S1.CoreVC
