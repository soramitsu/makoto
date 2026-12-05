import audit.NativeProof.Descent
import audit.NativeProof.DirectFormulaRaw

namespace NativeProof.CountdownDomain
open RawGround DirectFormula

def domain (i : Nat) := Raw.infixOp .ge (.var i) (.int 0)
def recursiveBranch (i : Nat) := Raw.unary .notP (.infixOp .lt (.var i) (.int 128))
def argument (i : Nat) := Raw.infixOp .div (.var i) (.int 128)
def decrease (i : Nat) := Raw.infixOp .and (.infixOp .le (.int 0) (.var i))
  (.infixOp .lt (argument i) (.var i))

/-- Evaluate both original premises, including the negated inner guard, under the
same integer binding. The other entries of the source environment are arbitrary. -/
theorem raw_path (i : Nat) (env : Env) (n : Int) (bound : env i = some (.z n)) :
    (original 5 (domain i) env = some (.p true) ∧
      original 5 (recursiveBranch i) env = some (.p true)) ↔ 128 ≤ n := by
  by_cases lo : n < 0 <;> by_cases small : n < 128 <;>
    simp [domain,recursiveBranch,original,walk,fromOption,evaluator,early,combine,unary,sourceInstruction,
      decode,carrier,kind,bound,lo,small] <;> omega

/-- The source quotient is in the domain of the callee. The strict decrease
is for exactly the natural rank appearing in the emitted termination clause. -/
theorem recursive_step (i : Nat) (env : Env) (n : Int) (bound : env i = some (.z n))
    (entry : original 5 (domain i) env = some (.p true))
    (branch : original 5 (recursiveBranch i) env = some (.p true)) :
    original 5 (argument i) env = some (.z (n/128)) ∧
    original 5 (domain i) (assign env i (.z (n/128))) = some (.p true) ∧
    original 5 (decrease i) env = some (.p true) ∧
    (n/128 + 1).toNat < (n+1).toNat := by
  have large := (raw_path i env n bound).mp ⟨entry,branch⟩
  have low : 0 ≤ n / 128 := Int.ediv_nonneg (by omega) (by decide)
  have strict : n / 128 < n := by omega
  have nn : ¬n < 0 := by omega
  have nq : ¬n / 128 < 0 := by omega
  refine ⟨?_,?_,?_,Descent.edge_decreases (.quotient n 128 (by omega) (by decide))⟩
  all_goals simp [argument,domain,decrease,original,walk,fromOption,evaluator,early,short,combine,
    sourceInstruction,decode,carrier,kind,bound,assign,GroundValues.arith,nn,nq,strict]

/-- All input integers have a defined result, including the out-of-domain
default that Ukehi inserts around the source body. -/
def Equations (f : Int → Int) : Prop :=
  ∀ n, f n = if 0 ≤ n then (if n < 128 then 1 else 1 + f (n/128)) else 0

/-- The value of any interpretation of the three source clauses is unique.
The induction follows the source argument and closes using its actual rank. -/
theorem unique (f g : Int → Int) (hf : Equations f) (hg : Equations g) (n : Int) : f n = g n := by
  rw [hf n,hg n]
  by_cases inside : 0 ≤ n
  · simp only [if_pos inside]
    by_cases small : n < 128
    · simp [small]
    · simp only [if_neg small, Int.add_right_inj]
      exact unique f g hf hg (n/128)
  · simp [inside]
termination_by (n+1).toNat
decreasing_by exact Descent.edge_decreases (.quotient n 128 (by omega) (by decide))

end NativeProof.CountdownDomain
