import CoreVCCallStable

/-! Mixed-width scalar calls with a second induction order. Each self edge
emits a lexicographic decrease obligation on its original caller path.
A later component can increase without violating strict descent. -/
namespace Makoto.S1.CoreVC.Calls.Rec
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def readsArgs (n : Nat) : Expr → Bool
  | .localVar i => i < n
  | .lit _ => true
  | .bin _ a b => readsArgs n a && readsArgs n b
  | .neg e => readsArgs n e
  | _ => false

def measure (f : Schema.Func) := f.decreases.mapM fun d => do
  let (.math,e) ← formula f true false 128 d | none
  guard (readsArgs f.params.length e)
  return e

def components (f : Schema.Func) : List Expr := (measure f).getD []

def value (s : State) (e : Expr) := (eval s none e).getD 0

def Smaller (f : Schema.Func) (t s : State) :=
  Tuple.Less ((components f).map (value t)) ((components f).map (value s))

def extra (f : Schema.Func) (p : Cursor) (site : Nat) (xs : List Term) :
    Option (List Goal) := do
  let rank ← measure f
  guard (!rank.isEmpty && rank.all (readsArgs f.params.length))
  let before ← rank.mapM (emitExpr p.path none)
  let after ← rank.mapM (emitExpr (substPath p.path.decls xs) none)
  return [goal f site p.path "termination" (Tuple.descent after before)]

/-- The lower call hypothesis supplies a finite successful execution at
one stack depth. The depth can depend on the actual arguments. -/
def Ready (ds : Schema.Program) (r : Rank) (i N : Nat) (f : Schema.Func) (entry : State) :=
  ∀ {j : Nat} {g : Schema.Func} {b : Body} {args : List Int},
    (r j < r i ∨ (j = i ∧ Smaller f (initial args) entry)) →
    5 ≤ j → ds.entry ≠ some j → ds.fns[j]? = some g →
    body g = some b → Admitted g b args →
    ∃ t x d, dispatch ds N d j args = some (t,x) ∧ Answer g b args t x

structure Progress (f : Schema.Func) (entry : State) (n : Nat)
    (trial : Nat → Run) (p : Cursor) (q : Report) : Prop where
  prior : p.path.decls <+: q.out.path.decls
  scope : Scoped p.path → Scoped q.out.path
  safe : ∀ {s : State} {ρ : Env}, Scoped p.path → Valid q.goals →
    Frame f s → Realizes p.path s ρ → Preserves f entry s →
    ∃ t σ threshold, (∀ d m, threshold ≤ d → n ≤ m → trial d m s = some t) ∧
      Frame f t ∧ Preserves f s t ∧ Realizes q.out.path t σ ∧ PrefixValues p.path ρ σ

theorem lift {f : Schema.Func} {entry : State} {n : Nat} {trial : Run}
    {p : Cursor} {q : Report} (h : Refines f n trial p q) :
    Progress f entry n (fun _ => trial) p q := by
  refine ⟨h.prior,h.scope,?_⟩
  intro s ρ sc valid frame real _
  obtain ⟨t,σ,run,rest⟩ := h.safe sc valid frame real
  exact ⟨t,σ,0,fun _ m _ => run m,rest⟩

def decreaseAt (f : Schema.Func) (p : Cursor) (site : Nat) (xs : List Term) (j i : Nat) :=
  if j = i then extra f p site xs else some []

def invoke (ds : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func)
    (p : Cursor) (site : Nat) (c : Site) : Option Report := do
  guard ((r c.target < r i ∨ c.target = i) ∧ 5 ≤ c.target ∧ ds.entry ≠ some c.target)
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
  let decrease ← decreaseAt f p site xs c.target i
  let post ← b.post.mapM (emitExpr (substPath (p.path.decls ++ [resultDecl site]) xs)
    (some (reply p)))
  let name := spelling (p.supply.version c.dst) (sourceOrigin d)
  return ⟨resume p site c.dst ty name post,obligations f p site 1 pre ++ decrease⟩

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

end Makoto.S1.CoreVC.Calls.Rec
