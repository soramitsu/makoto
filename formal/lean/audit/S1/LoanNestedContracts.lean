import LoanNestedEvidence

/-! Recover the actual scalar specifications of count and step, plus
the loop clauses in preorder. This pass retains annotations discarded
by the control reader. It requires both readers to see the same program. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Contracts
open Makoto.S1.CoreVC (Expr)
open Steps
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 30000000

structure LoopSpec where
  site : Nat
  invariant : Expr
  decreases : Expr

def annotations (f : Schema.Func) : Nat → List Schema.Stmt → Option (List LoopSpec)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,x::xs => do
    let rest ← annotations f n xs
    match x.kind with
    | .If _ a b => return (← annotations f n a) ++ (← annotations f n b) ++ rest
    | .While head _ inv dec body false =>
      let [assertion] := inv | none
      let [rank] := dec | none
      guard (assertion.origin == .Inline || assertion.origin == .SpecFile)
      let prop ← CoreVC.prop f false false assertion.prop
      let (.math,e) ← CoreVC.formula f false false 128 rank | none
      guard (← annotations f n head).isEmpty
      return ⟨x.site,prop,e⟩ :: ((← annotations f n body) ++ rest)
    | .Break _ | .Continue _ | .Return _ | .Let _ (.Binary .Sub _ _) => return rest
    | _ =>
      let _ ← Loop.read x
      return rest

structure Function where
  pre : List Expr
  post : List Expr
  loops : List LoopSpec

def specification (p : Schema.Program) (id : Nat) : Option Function := do
  let f ← p.fns[id]?
  guard (f.intrinsic.isNone && f.effects.isEmpty && !f.mayDiverge &&
    f.traitContract.isNone && f.decreases.isEmpty)
  return ⟨← CoreVC.clauses f false f.requires,← CoreVC.clauses f true f.ensures,
    ← annotations f 32 (← f.body)⟩

def countClaim : Expr := .bin .eq .result (.localVar 0)
def conservation : Expr := .bin .eq (.bin .add (.localVar 3) (.localVar 2)) (.localVar 0)
def helper : Function := ⟨[.bin .gt (.localVar 0) (.lit 0)],
  [.bin .eq .result (.bin .sub (.localVar 0) (.lit 1))],[]⟩
def mainSpec (loops : List LoopSpec) : Function := ⟨[],[countClaim],loops⟩
def outer : LoopSpec := ⟨3,conservation,.localVar 2⟩
def nestedLoop : LoopSpec := ⟨9,conservation,.localVar 0⟩

theorem count_spec : specification program 9 = some (mainSpec [outer,nestedLoop]) := by core_refl
theorem plain_spec : specification merged 9 =
    some (mainSpec [⟨2,conservation,.localVar 2⟩]) := by core_refl
theorem step_spec : specification program 10 = some helper := by core_refl
theorem plain_step_spec : specification merged 10 = some helper := by core_refl

def number : Option Value → Option Int
  | some (.scalar (.num _ n)) => some n
  | _ => none

def scalarState (s : Frame) : Bridge.State := fun j => number (s j)

def Satisfied (s : Frame) (result : Option Value) (clauses : List Expr) :=
  ∀ e ∈ clauses, CoreVC.eval (scalarState s) (number result) e = some 1

def At (spec : LoopSpec) (s : Frame) (rank : Int) :=
  CoreVC.eval (scalarState s) none spec.invariant = some 1 ∧
  CoreVC.eval (scalarState s) none spec.decreases = some rank ∧ 0 ≤ rank

theorem invariants {n k i : Int} {r : Steps.Input} {s : Frame}
    (header : Header n k i) (live : Ready n k i r s) : At outer s k ∧ At nestedLoop s n := by
  obtain ⟨arg,_,left,total⟩ := live
  have inv : CoreVC.eval (scalarState s) none conservation = some 1 := by
    simp [conservation,CoreVC.eval,scalarState,number,Value.num,total,left,arg,Bridge.compute,header.inv]
  exact ⟨⟨inv,by simp [outer,CoreVC.eval,scalarState,left,Value.num,number],header.left.1⟩,
    ⟨inv,by simp [nestedLoop,CoreVC.eval,scalarState,arg,Value.num,number],header.input.1⟩⟩

#print axioms count_spec
#print axioms plain_spec
#print axioms step_spec
#print axioms plain_step_spec
#print axioms invariants
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Contracts
