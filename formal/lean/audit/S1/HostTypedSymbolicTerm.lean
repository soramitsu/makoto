import HostTypedSymbolicCall
import HostTypedDriverTerm

/-! Normalize data values, preserving the original meanings of
    variables, assignments and recursive applications. Never use a
    numerical result as a replacement for a proposition. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def math (op : Op) (a b : Form) : Option Form :=
  match op with
  | .add => some (a.add b)
  | .sub => some (a.sub b)
  | .mul => Form.arithmetic .Mul a b
  | _ => none

def expression (p : Schema.Program) (t : Table) (vs : List Var) (hs : List Term) :
    Nat → Term → Option Form
  | 0,_ => none
  | n+1,q =>
    let work := expression p t vs hs n
    match q with
    | .int k => some (Form.constant k)
    | .var x =>
      match Driver.alias x hs with
      | some a => work a
      | none => binder x vs
    | .neg a => do return Form.scale (-1) (← work a)
    | .bin op a b => do math op (← work a) (← work b)
    | .app i args => do
      guard (permitted hs args)
      invoke p t i (← gather work args)
    | _ => none

theorem calculated {op : Op} {a b f : Form} (ok : math op a b = some f) (xs : List Int) :
    numeric op (Form.run xs a) (Form.run xs b) = Form.run xs f := by
  unfold math at ok
  split at ok <;> try contradiction
  · cases ok; rw [Form.runAdd]; rfl
  · cases ok; rw [Form.runSub]; rfl
  have equal := congrArg Image.num (Form.calculated ok xs false)
  exact equal

variable [M : Meaning] {p : Schema.Program} {u : Groups.Scheme} {t : Table}
    {n : Nat} {ρ : Valuation} {vs : List Var} {hs : List Term}

theorem exactValues (all : ∀ c, Law p t M c) (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name))
    (facts : ∀ h ∈ hs, h.holds p ρ) (n : Nat) :
    Exact p M ρ (coordinatesOf ρ vs) (expression p t vs hs n) := by
  induction n with
  | zero => intro _ _ bad; contradiction
  | succ n ih =>
    intro q f ok
    rw [expression.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    · cases ok; rw [Term.valInt,Form.runConst]
    · split at ok
      · rename_i a hit
        exact (Driver.aliased facts hit).trans (ih ok)
      exact bound well ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨a,ha,rfl⟩ := ok
      rw [Term.valNeg,ih ha,Image.numInt,Form.runScale,Int.neg_one_mul]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨a,ha,b,hb,hit⟩ := ok
      rw [Term.valBin,ih ha,ih hb,Image.numInt,Image.numInt,calculated hit]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
      obtain ⟨_,domain,forms,args,hit⟩ := ok
      exact invoked all facts domain ih args hit

#print axioms calculated
#print axioms exactValues
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
