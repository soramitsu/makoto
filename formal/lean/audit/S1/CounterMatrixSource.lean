import CounterMatrices

/-! Second translation starting with the rule-2 Ukehi trees. The native direct
    parser, binder pass, affine arithmetic, intern table, scheduler, coefficient
    packer and embedded checker run here. There is no input graph. -/
namespace Makoto.S1.Counter.Matrices.Source

open NativeProof CoreJson RawGround CoreVC.Native
open Loans.Nested.Borrow.Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

inductive SortOf where
  | num | bit | prop | seq | other
  deriving DecidableEq

def carrier : J → Option SortOf
  | .str "Int" => some .num
  | .str "Bool" => some .bit
  | .arr [.str "list",_] => some .seq
  | .arr [.str "named",_,_] => some .other
  | _ => none

def join (top : Bool) : String → SortOf → Option (Infix × SortOf)
  | "eq",.seq => if top then some (.eq,.prop) else none
  | "eq",.num | "eq",.bit => some (.eq,.prop)
  | "ne",.num | "ne",.bit => some (.ne,.prop)
  | "le",.num => some (.le,.prop)
  | "gt",.num => some (.gt,.prop)
  | "lt",.num => some (.lt,.prop)
  | "add",.num => some (.add,.num)
  | "sub",.num => some (.sub,.num)
  | "imp",.prop => some (.imp,.prop)
  | "and",.prop => some (.and,.prop)
  | "or",.prop => some (.or,.prop)
  | _,_ => none

def term (types : List SortOf) : Nat → Bool → J → Option (SortOf × Raw)
  | 0,_,_ => none
  | _+1,_,.arr [.str "int",.str n] => do return (.num, .int (← n.toNat?))
  | _+1,_,.arr [.str "bool",.bool b] => some (.bit, .bool b)
  | _+1,_,.arr [.str "var",.nat i] => do return (← types[i]?, .var i)
  | f+1,_,.arr [.str "decide",x] => do
    let (.prop,p) ← term types f false x | none
    return (.bit,.app (.const "decide") [p])
  | f+1,_,.arr [.str "app",.str "Makoto.Seq.len",.arr [s]] => do
    let (.seq,x) ← term types f false s | none
    return (.num,x)
  | f+1,top,.arr [.str op,x,y] => do
    let (a,l) ← term types f false x
    let (b,r) ← term types f false y
    guard (a = b)
    let (k,t) ← join top op a
    return (t,.infixOp k l r)
  | _,_,_ => none

def proposition (ts : List SortOf) (top : Bool) (t : J) : Option Raw := do
  let (.prop,p) ← term ts 128 top t | none
  return p

structure Path where
  root : Nat
  fields : List String
  deriving DecidableEq

def path : Nat → J → Option Path
  | 0,_ => none
  | _+1,.arr [.str "var",.nat i] => some ⟨i,[]⟩
  | f+1,.arr [.str "proj",x,.str field] => do
    let p ← path f x
    return {p with fields := p.fields ++ [field]}
  | _,_ => none

def conjuncts : Nat → J → List J
  | 0,_ => []
  | f+1,.arr [.str "and",x,y] => conjuncts f x ++ conjuncts f y
  | _+1,x => [x]

def literal (p : Path) (facts : List J) : Option Nat :=
  facts.findSome? fun
    | .arr [.str "eq",.arr [.str "app",.str "Makoto.Seq.len",.arr [s]],.arr [.str "int",.str n]] =>
        if path 64 s == some p then n.toNat? else none
    | _ => none

def substitute (p : Path) (facts : List J) : Option Path :=
  facts.findSome? fun
    | .arr [.str "eq",.arr [.str "var",.nat x],.arr [.str "var",.nat y]] =>
        if x == p.root then some {p with root := y} else none
    | _ => none

def boundAt (alias : Bool) (hs : List J) (claim : J) : Option (Nat × Nat × Bool) := do
  let .arr [.str op,.arr [.str "int",.str i],
    .arr [.str "app",.str "Makoto.Seq.len",.arr [s]]] := claim | none
  guard (op == "lt" || op == "le")
  let facts := hs.flatMap (conjuncts 128)
  let p ← path 64 s
  let q ← if alias then substitute p facts else some p
  return (← i.toNat?, ← literal q facts, op == "lt")

def window (ts : List SortOf) (hs : List J) (claim : J) : Option Raw := do
  let .arr [.str "gt",.arr [.str "app",.str "Makoto.Seq.len",.arr [
      .arr [.str "app",.str "Makoto.V2.list_slice",.arr [s,a,b]]]],.arr [.str "int",.str "0"]] :=
    claim | none
  let n ← literal (← path 64 s) (hs.flatMap (conjuncts 128))
  let (.num,lo) ← term ts 128 false a | none
  let (.num,hi) ← term ts 128 false b | none
  return .infixOp .and (.infixOp .le (.int 0) lo)
    (.infixOp .and (.infixOp .lt lo hi) (.infixOp .le hi (.int n)))

structure Source where
  ds : List MixedDeclarations.Decl
  claim : Raw
  hyps : List Raw

/-- Each list is represented by its length. Its lower bound is a positive
    premise, as is equality of two such lengths only for a whole positive
    equality. Unsupported hypotheses are dropped as a whole. -/
def project (carriers hs : List J) (claim : J) (field : Bool) : Option Source := do
  let ts ← carriers.mapM carrier
  let goal ← if field then window ts hs claim else proposition ts false claim
  let ds := ts.zipIdx.map fun (t,i) =>
    (i, if t == .bit then BinderRead.Kind.bool else if t == .other then .other else .int)
  let facts := ts.zipIdx.reverse.filterMap fun (t,i) =>
    if t == .seq then some (Raw.infixOp .le (.int 0) (.var i)) else none
  return ⟨ds,goal,facts ++ hs.filterMap (proposition ts true)⟩

def translated (s : Source) (h : Scheduler.Hints) :=
  MixedGoal.prepareSource s.ds s.claim s.hyps 128 .disabled h 200000

def replay (s : Source) (h : Scheduler.Hints) (g : Evidence.Input) (r : Receipt) : Bool :=
  match translated s h, EvidenceRead.read r.bytes with
  | some (w,rs), some c =>
    decide (g.width = w ∧ g.signed = rs.map (List.map (encode w))) &&
    MixedReceipt.check kernel 32768 w rs c.weights
  | _,_ => false

def Entailed (s : Source) {α : Type} (rho : Nat → BinderRead.Source α) : Prop :=
  MixedDeclarations.Typed s.ds rho →
  (∀ p ∈ s.hyps, DirectFormula.original 128 p (MixedGoal.sourceEnv s.ds rho) = some (.p true)) →
  DirectFormula.original 128 s.claim (MixedGoal.sourceEnv s.ds rho) = some (.p true)

theorem checked {s : Source} {h : Scheduler.Hints} {g : Evidence.Input} {r : Receipt}
    (ok : replay s h g r = true) {α : Type} (rho : Nat → BinderRead.Source α) : Entailed s rho := by
  unfold replay at ok
  split at ok <;> try contradiction
  rename_i w rs c ran _
  exact MixedReceipt.checked_source _ _ _ _ _ _ _ w rs ran kernel 32768 c.weights
    (Bool.and_eq_true_iff.mp ok).2 rho

#print axioms checked
end Makoto.S1.Counter.Matrices.Source

