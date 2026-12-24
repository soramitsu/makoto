import CoreVCRelease

/-! While programs over checked scalar blocks. Each head and body is a
complete branching block. The bound on its syntax is independent of the
number of times a loop may execute. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Cycle where
  site : Nat
  head : List Schema.Stmt
  test : Expr
  invs : List Expr
  rank : List Expr
  body : List Schema.Stmt

inductive Segment where
  | straight (a : Schema.Stmt)
  | cycle (w : Cycle)

def invariant (f : Schema.Func) (a : Schema.Clause) : Option Expr := do
  guard (a.origin == .Inline || a.origin == .SpecFile)
  prop f false false a.prop

def component (f : Schema.Func) (a : Schema.Spec) : Option Expr := do
  let (.math,x) ← formula f false false 128 a | none
  return x

def parse (f : Schema.Func) (a : Schema.Stmt) : Option Segment := do
  match a.kind with
  | .While head cond invs rank body false =>
    guard (!rank.isEmpty)
    let test ← expect f cond .flag
    return .cycle ⟨a.site,head,test,← invs.mapM (invariant f),← rank.mapM (component f),body⟩
  | _ => return .straight a

def iterate (f : Schema.Func) (m : Nat) (w : Cycle) : Nat → State → Option State
  | 0,_ => none
  | d+1,s => do
    let t ← execute f m w.head s
    let x ← eval t none w.test
    if x = 0 then return t
    guard (x = 1)
    iterate f m w d (← execute f m w.body t)

def step (f : Schema.Func) (m d : Nat) : Segment → State → Option State
  | .straight a => execute f m [a]
  | .cycle w => iterate f m w d

def run (f : Schema.Func) (m d : Nat) : List Segment → State → Option State
  | [],s => some s
  | a :: rest,s => do
    let t ← step f m d a s
    run f m d rest t

/-- The same bounded walk as the block generator. A failed generation
never reaches the soundness rule. The footprint includes both branches. -/
def touches (f : Schema.Func) (i : Nat) : Nat → List Schema.Stmt → Bool
  | 0,_ => true
  | _+1,[] => false
  | n+1,a :: rest =>
    let now := match action f a.kind with
      | some (.write dst ..) => i == dst
      | some (.branch _ yes no) => touches f i n yes || touches f i n no
      | some (.check _) => false
      | none => true
    now || touches f i n rest

def mark (f : Schema.Func) (n : Nat) (w : Cycle) (i : Nat) :=
  touches f i n w.head || touches f i n w.body

def forget (p : Cursor) (changed : Nat → Bool) : Cursor :=
  {p with path := {p.path with vars := fun i => if changed i then none else p.path.vars i}}

def live (f : Schema.Func) (p : Cursor) (changed : Nat → Bool) : List Nat :=
  (List.range f.locals.length).filter fun i => changed i && (p.path.vars i).isSome

def cut (f : Schema.Func) (p : Cursor) (changed : Nat → Bool) : Option Cursor :=
  params f (forget p changed) (live f p changed)

def chain (f : Schema.Func) (site : Nat) (kind : String) :
    Cursor → Nat → List Term → List Goal
  | _,_,[] => []
  | p,i,q :: qs => goal f site p.path kind q i :: chain f site kind (p.learn [q]) (i+1) qs

def obligations (f : Schema.Func) (w : Cycle) (p : Cursor) (entry : List Term)
    (head back : Report) (kept old now : List Term) :=
  chain f w.site "invariant_entry" p 1 entry ++
    (chain f w.site "invariant_preserved" back.out 1 kept ++
      ([goal f w.site (back.out.learn kept).path "termination" (Tuple.descent now old)] ++
        (head.goals ++ back.goals)))

def compileWhile (f : Schema.Func) (n : Nat) (w : Cycle) (p : Cursor) : Option Report := do
  guard (plain f .flag w.test)
  let entry ← w.invs.mapM (emitExpr p.path none)
  let fresh ← cut f p (mark f n w)
  let inv ← w.invs.mapM (emitExpr fresh.path none)
  let before := fresh.learn inv
  let old ← w.rank.mapM (emitExpr before.path none)
  let head ← generate f n w.head before
  let v ← emitExpr head.out.path none w.test
  let back ← generate f n w.body (head.out.learn [.eq v (.bool true)])
  let kept ← w.invs.mapM (emitExpr back.out.path none)
  let now ← w.rank.mapM (emitExpr back.out.path none)
  let exit := head.out.learn [.eq v (.bool false)]
  return ⟨⟨exit.path,back.out.supply⟩,obligations f w p entry head back kept old now⟩

def compileStep (f : Schema.Func) (n : Nat) : Segment → Cursor → Option Report
  | .straight a => generate f n [a]
  | .cycle w => compileWhile f n w

def compile (f : Schema.Func) (n : Nat) : List Segment → Cursor → Option Report
  | [],p => some ⟨p,[]⟩
  | a :: rest,p => do
    let q ← compileStep f n a p
    let more ← compile f n rest q.out
    return ⟨more.out,q.goals ++ more.goals⟩

/-- Every reached iteration consumes one tick, including the exit test. -/
structure Safe (f : Schema.Func) (n : Nat) (trial : Nat → Nat → State → Option State)
    (p : Cursor) (q : Report) : Prop where
  scope : Scoped p.path → Scoped q.out.path
  safe : ∀ {s : State} {ρ : Env}, Scoped p.path → Valid q.goals →
    Frame f s → Realizes p.path s ρ →
    ∃ t σ ticks, (∀ m d, n ≤ m → ticks ≤ d → trial m d s = some t) ∧
      Frame f t ∧ Preserves f s t ∧ Realizes q.out.path t σ

end Makoto.S1.CoreVC.Loop
