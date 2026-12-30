import HostTypedGuardedLaw
import HostTypedSymbolicTerm

/-! Convert original binder variables into coordinates. Use the
    checked callee rule for applications in goals. Assignment
    equations will be hypotheses, not substitutions into guards. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def expression (p : Schema.Program) (t : Table) (n : Nat) (rs : Rows) (vs : List Var) :
    Nat → Term → Option Form
  | 0,_ => none
  | k+1,q =>
    let work := expression p t n rs vs k
    match q with
    | .int x => some (Form.constant x)
    | .var x => binder x vs
    | .neg a => do return Form.scale (-1) (← work a)
    | .bin op a b => do math op (← work a) (← work b)
    | .app i args => do invoke p t n rs i (← gather work args)
    | _ => none

def rows (work : Term → Option Form) : Term → Option Rows
  | .bin .and a b => do return (← rows work a) ++ (← rows work b)
  | .bin op a b => do relation op (← work a) (← work b)
  | _ => none

variable [M : Meaning] {p : Schema.Program} {t : Table} {rs ts : Rows}
    {ρ : Valuation} {vs : List Var} {xs : List Int} {work : Term → Option Form} {q : Term}

theorem exactValues (all : ∀ c, Law p t M c) (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name))
    (facts : Holds (coordinatesOf ρ vs) rs) (n k : Nat) :
    Exact p M ρ (coordinatesOf ρ vs) (expression p t n rs vs k) := by
  induction k with
  | zero => intro _ _ bad; contradiction
  | succ k ih =>
    intro q f ok
    rw [expression.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    · cases ok; rw [Term.valInt,Form.runConst]
    · exact Symbolic.bound well ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨a,ha,rfl⟩ := ok
      rw [Term.valNeg,ih ha,Image.numInt,Form.runScale,Int.neg_one_mul]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨a,ha,b,hb,hit⟩ := ok
      rw [Term.valBin,ih ha,ih hb,Image.numInt,Image.numInt,Symbolic.calculated hit]
    · obtain ⟨forms,args,hit⟩ := Option.bind_eq_some_iff.mp ok
      rw [Term.valApp]
      exact applied facts hit (gathered ih args) (all _)

theorem exactRows (exactData : Exact p M ρ xs work) (ok : rows work q = some ts) :
    q.holds p ρ ↔ Holds xs ts := by
  fun_induction rows work q generalizing ts
  case case1 a b ih jh =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨l,hl,r,hr,rfl⟩ := ok
    rw [Term.holdsAnd,append,ih hl,jh hr]
  case case2 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,hit⟩ := ok
    exact proposition (exactData ha) (exactData hb) hit
  case case3 => contradiction

#print axioms exactValues
#print axioms exactRows
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
