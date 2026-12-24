import CoreVCLoopOutcomes
import CoreVCRecOutcomes

/-! One execution and one VC generator for arbitrarily nested combinations
of the mixed-width block, call and loop fragments. Syntax depth decreases
on structured descent. The other budget limits both stack depth and each
loop independently. A nested computation need not share a consumable
counter with its continuation. -/
namespace Makoto.S1.CoreVC.Calls.Mixed
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Op where
  | basic (a : Sum Action Site)
  | cycle (w : Loop.Cycle)

def decode (f : Schema.Func) (s : Schema.Stmt) : Option Op := do
  match ← Loop.parse f s with
  | .straight a => return .basic (← instruction f a.kind)
  | .cycle w => return .cycle w

abbrev Block := List Schema.Stmt → State → Option State

def iterate (nested : Block) (w : Loop.Cycle) : Nat → State → Option State
  | 0,_ => none
  | k+1,s => do
    let t ← nested w.head s
    let x ← eval t none w.test
    if x = 0 then pure t else
      guard (x = 1)
      iterate nested w k (← nested w.body t)

def performOp (run : Runner) (f : Schema.Func) (d : Nat) (nested : Block) :
    Op → State → Option State
  | .basic a => step run f nested a
  | .cycle w => iterate nested w d

def execute (run : Runner) (f : Schema.Func) (d : Nat) : Nat → Block
  | 0,_,_ => none
  | _+1,[],s => some s
  | n+1,a :: rest,s => do
    let op ← decode f a
    let t ← performOp run f d (execute run f d n) op s
    execute run f d n rest t

/-- Validity is derived by the generator. The monitored interpreter also
checks the exact values reaching each call. The direct semantics below
has no such check. -/
def validArgs (f : Schema.Func) (xs : List Int) :=
  (List.range xs.length).all fun i =>
    match slot f i, xs[i]? with
    | some ty, some v => decide (ty.fits v)
    | _, _ => false

theorem args_iff {f : Schema.Func} {xs : List Int} :
    validArgs f xs = true ↔ Frame f (initial xs) := by
  simp only [validArgs,List.all_eq_true,List.mem_range]
  constructor
  · intro h i v seen
    have lt := (List.getElem?_eq_some_iff.mp seen).choose
    specialize h i lt
    change xs[i]? = some v at seen
    rw [seen] at h
    cases found : slot f i with
    | none => rw [found] at h; contradiction
    | some ty =>
      rw [found] at h
      exact ⟨ty,rfl,of_decide_eq_true h⟩
  · intro h i lt
    obtain ⟨ty,found,ok⟩ := h i _ (List.getElem?_eq_getElem lt)
    rw [found,List.getElem?_eq_getElem lt]
    exact decide_eq_true ok

def eligibleCall (ds : Schema.Program) (i : Nat) (f : Schema.Func) (b : Body) (xs : List Int) :=
  decide (5 ≤ i) && decide (ds.entry ≠ some i) && (xs.length == f.params.length) &&
    validArgs f xs && checkPre (initial xs) b.pre

theorem eligible_iff {ds : Schema.Program} {i : Nat} {f : Schema.Func} {b : Body} {args : List Int} :
    eligibleCall ds i f b args = true ↔ 5 ≤ i ∧ ds.entry ≠ some i ∧ Admitted f b args := by
  simp only [eligibleCall,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,args_iff,
    checkPre_iff,Admitted,and_assoc]

theorem eligible_of {ds : Schema.Program} {i : Nat} {f : Schema.Func} {b : Body} {args : List Int}
    (idx : 5 ≤ i) (other : ds.entry ≠ some i) (adm : Admitted f b args) :
    eligibleCall ds i f b args = true :=
  eligible_iff.mpr ⟨idx,other,adm⟩

def dispatch (ds : Schema.Program) (m : Nat) : Nat → Runner
  | 0,_,_ => none
  | d+1,i,args => do
    let f ← ds.fns[i]?
    let b ← body f
    guard (eligibleCall ds i f b args)
    let s ← execute (dispatch ds m d) f d m b.stmts (initial args)
    let v ← eval s none b.result
    return (s,v)

def direct (ds : Schema.Program) (m : Nat) : Nat → Runner
  | 0,_,_ => none
  | d+1,i,args => do
    let f ← ds.fns[i]?
    let b ← body f
    let s ← execute (direct ds m d) f d m b.stmts (initial args)
    let v ← eval s none b.result
    return (s,v)

/-- Read the entire syntactic write footprint, including the caller
destination of a call. Under-declaring a nested effect would let the
generator carry an obsolete symbolic value across a loop back edge. -/
def writes (f : Schema.Func) (i : Nat) : Nat → List Schema.Stmt → Bool
  | 0,_ => true
  | _+1,[] => false
  | n+1,a :: rest =>
    let now := match decode f a with
      | some (.basic (.inl (.write dst ..))) => i == dst
      | some (.basic (.inl (.branch _ l r))) => writes f i n l || writes f i n r
      | some (.basic (.inl (.check _))) => false
      | some (.basic (.inr c)) => i == c.dst
      | some (.cycle w) => writes f i n w.head || writes f i n w.body
      | none => true
    now || writes f i n rest

def mark (f : Schema.Func) (n : Nat) (w : Loop.Cycle) (i : Nat) :=
  writes f i n w.head || writes f i n w.body

def compileWhile (f : Schema.Func) (n : Nat) (nested : Compiler) (w : Loop.Cycle) (p : Cursor) : Option Report := do
  guard (plain f .flag w.test)
  let entry ← w.invs.mapM (emitExpr p.path none)
  let fresh ← Loop.cut f p (mark f n w)
  let inv ← w.invs.mapM (emitExpr fresh.path none)
  let before := fresh.learn inv
  let old ← w.rank.mapM (emitExpr before.path none)
  let head ← nested w.head before
  let v ← emitExpr head.out.path none w.test
  let back ← nested w.body (head.out.learn [.eq v (.bool true)])
  let kept ← w.invs.mapM (emitExpr back.out.path none)
  let now ← w.rank.mapM (emitExpr back.out.path none)
  let exit := head.out.learn [.eq v (.bool false)]
  return ⟨⟨exit.path,back.out.supply⟩,Loop.obligations f w p entry head back kept old now⟩

def emitOp (ds : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func)
    (n site : Nat) (nested : Compiler) (p : Cursor) : Op → Option Report
  | .basic a => Rec.emit ds r i f site nested p a
  | .cycle w => compileWhile f n nested w p

def generate (ds : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func) : Nat → Compiler
  | 0,_,_ => none
  | _+1,[],p => some ⟨p,[]⟩
  | n+1,a :: rest,p => do
    let op ← decode f a
    let first ← emitOp ds r i f n a.site (generate ds r i f n) p op
    let later ← generate ds r i f n rest first.out
    return ⟨later.out,first.goals ++ later.goals⟩

def Ready (ds : Schema.Program) (r : Rank) (i N : Nat) (f : Schema.Func) (entry : State) :=
  ∀ {j : Nat} {g : Schema.Func} {b : Body} {args : List Int},
    (r j < r i ∨ (j = i ∧ Rec.Smaller f (initial args) entry)) →
    5 ≤ j → ds.entry ≠ some j → ds.fns[j]? = some g →
    body g = some b → Admitted g b args →
    ∃ t x d, dispatch ds N d j args = some (t,x) ∧ Answer g b args t x

def Verifies (ds : Schema.Program) (r : Rank) (i N : Nat) (entry : State)
    (f : Schema.Func) (n : Nat) :=
  ∀ {code : List Schema.Stmt} {p : Cursor} {q : Report},
    generate ds r i f n code p = some q →
    Rec.Progress f entry n (fun d m => execute (dispatch ds N d) f d m code) p q

end Makoto.S1.CoreVC.Calls.Mixed
