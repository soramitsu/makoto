import CoreVCRelease

/-! Direct value calls over the complete mixed-width fragment. The executor
uses fresh callee frames and checks preconditions before entering a body.
No result is supplied by the symbolic generator or by an assumed contract. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Rank := Nat → Nat
abbrev Runner := Nat → List Int → Option (State × Int)

structure Site where
  dst : Nat
  target : Nat
  args : List Schema.Arg

def instruction (f : Schema.Func) : Schema.StmtKind → Option (Sum Action Site)
  | .Call (some dst) (.Fn j) args [] => some (.inr ⟨dst,j,args⟩)
  | a => Sum.inl <$> action f a

/-- The count includes only live value arguments. This fragment is
call-by-value and has neither reference arguments nor move operands. -/
def actuals (f g : Schema.Func) : Nat → List Schema.Arg → Option (List Expr)
  | _,[] => some []
  | i,.Value x :: rest => do
    let k ← slot g i
    let e ← expect f x k
    guard (plain f k e)
    return e :: (← actuals f g (i+1) rest)
  | _,_ => none

def readArgs (f : Schema.Func) (s : State) : List Schema.Arg → Option (List Int)
  | [] => some []
  | .Value x :: rest => do
    let (_,e) ← operand f x
    return (← eval s none e) :: (← readArgs f s rest)
  | _ => none

def call (run : Runner) (f : Schema.Func) (c : Site) (s : State) : Option State := do
  let args ← readArgs f s c.args
  let (_,x) ← run c.target args
  let ty ← slot f c.dst
  guard (ty.fits x)
  return Bridge.set s c.dst x

def step (run : Runner) (f : Schema.Func) (nested : List Schema.Stmt → State → Option State) :
    Sum Action Site → State → Option State
  | .inl op => perform nested op
  | .inr c => call run f c

def execute (run : Runner) (f : Schema.Func) : Nat → List Schema.Stmt → State → Option State
  | 0,_,_ => none
  | _+1,[],s => some s
  | n+1,a :: rest,s => do
    let op ← instruction f a.kind
    let t ← step run f (execute run f n) op s
    execute run f n rest t

def checkPre (s : State) (qs : List Expr) := qs.all (fun q => eval s none q == some 1)

/-- A separate budget for call stack depth and for each block. A successful
answer exposes both the terminal frame and the concrete integer result. -/
def dispatch (ds : Schema.Program) (m : Nat) : Nat → Runner
  | 0,_,_ => none
  | d+1,i,args => do
    let f ← ds.fns[i]?
    let b ← body f
    guard (args.length == f.params.length && checkPre (initial args) b.pre)
    let s ← execute (dispatch ds m d) f m b.stmts (initial args)
    let v ← eval s none b.result
    return (s,v)

def Answer (f : Schema.Func) (b : Body) (args : List Int) (s : State) (x : Int) :=
  eval s none b.result = some x ∧ b.ret.fits x ∧ TrueAt s (some x) b.post ∧
  Frame f s ∧ Preserves f (initial args) s

/-- Only targets of strictly lower rank are available at a call site.
The whole-table theorem proves this hypothesis by induction. -/
def Available (ds : Schema.Program) (r : Rank) (i : Nat) (run : Runner) :=
  ∀ {j : Nat} {g : Schema.Func} {b : Body} {args : List Int},
    r j < r i → 5 ≤ j → ds.entry ≠ some j → ds.fns[j]? = some g →
    body g = some b → Admitted g b args →
    ∃ t x, run j args = some (t,x) ∧ Answer g b args t x

def substPath (decls : List (String × Carrier)) (xs : List Term) : Path :=
  {decls,vars := fun i => xs[i]?}

def reply (p : Cursor) := Term.var p.path.decls.length
def fresh (p : Cursor) := Term.var (p.path.decls.length + 1)

def resultDecl (site : Nat) : String × Carrier := ("cr" ++ toString site,.int)

def resume (p : Cursor) (site dst : Nat) (ty : Schema.IntTy) (name : String)
    (facts : List Term) : Cursor :=
  let dest := (name,Carrier.int)
  let vars := fun j => if j = dst then some (fresh p) else p.path.vars j
  let decls := p.path.decls ++ [resultDecl site,dest]
  let facts := p.path.facts ++ [bound ty (reply p)] ++ facts ++ [.eq (fresh p) (reply p)]
  let version := fun j => if j = dst then p.supply.version dst + 1 else p.supply.version j
  ⟨{vars,decls,facts},{p.supply with version, allocated := dest :: resultDecl site :: p.supply.allocated}⟩

def obligations (f : Schema.Func) (p : Cursor) (site : Nat) : Nat → List Term → List Goal
  | _,[] => []
  | n,t :: ts => goal f site p.path "precondition" t n :: obligations f p site (n+1) ts

def invoke (ds : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func)
    (p : Cursor) (site : Nat) (c : Site) : Option Report := do
  guard (r c.target < r i ∧ 5 ≤ c.target ∧ ds.entry ≠ some c.target)
  let g ← ds.fns[c.target]?
  let b ← body g
  let .num ty := b.ret | none
  guard (c.args.length = g.params.length ∧ f.params.length ≤ c.dst ∧
    p.path.vars c.dst = none ∧ slot f c.dst = some (.num ty))
  let d ← f.locals[c.dst]?
  let .Temp _ := d.origin | none
  let es ← actuals f g 0 c.args
  let xs ← es.mapM (emitExpr p.path none)
  let pre ← b.pre.mapM (emitExpr (substPath p.path.decls xs) none)
  let post ← b.post.mapM (emitExpr (substPath (p.path.decls ++ [resultDecl site]) xs)
    (some (reply p)))
  let name := spelling (p.supply.version c.dst) (sourceOrigin d)
  return ⟨resume p site c.dst ty name post,obligations f p site 1 pre⟩

def emit (ds : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func)
    (site : Nat) (nested : Compiler) (p : Cursor) : Sum Action Site → Option Report
  | .inl op => emitAction f site nested p op
  | .inr c => invoke ds r i f p site c

def generate (ds : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func) : Nat → Compiler
  | 0,_,_ => none
  | _+1,[],p => some ⟨p,[]⟩
  | n+1,a :: rest,p => do
    let op ← instruction f a.kind
    let first ← emit ds r i f a.site (generate ds r i f n) p op
    let later ← generate ds r i f n rest first.out
    return ⟨later.out,first.goals ++ later.goals⟩

end Makoto.S1.CoreVC.Calls
