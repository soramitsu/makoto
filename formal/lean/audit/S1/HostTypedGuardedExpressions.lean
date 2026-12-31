import HostTypedGuardedRows
import HostTypedSymbolicBasis

/-! Interpret local integer arithmetic in a precondition. There is
    no call to a specification in a guard accepted here. Consequently
    checking a domain never assumes the result it is about to use. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def arithmetic (env : Vars) : Nat → Spec → Option Form
  | 0,_ => none
  | n+1,e =>
    let work := arithmetic env n
    match e with
    | ⟨.Local i,.MathInt,_⟩ => env i
    | ⟨.Int s,.MathInt,_⟩ => s.toInt?.map Form.constant
    | ⟨.IntMin t,.MathInt,_⟩ => some (Form.constant (Goal.low t))
    | ⟨.IntMax t,.MathInt,_⟩ => some (Form.constant (Goal.high t))
    | ⟨.Neg a,.MathInt,_⟩ => do return Form.scale (-1) (← work a)
    | ⟨.Binary op a b,.MathInt,_⟩ => do Form.arithmetic op (← work a) (← work b)
    | _ => none

def guardRows (env : Vars) (n : Nat) : Spec → Option Rows
  | ⟨.Binary op a b,.Bool,_⟩ => do
    guard (a.ty = .MathInt ∧ b.ty = .MathInt)
    relation (intOp op) (← arithmetic env n a) (← arithmetic env n b)
  | _ => none

def clauses (env : Vars) (n : Nat) : List Clause → Option Rows
  | [] => some []
  | c::cs => do return (← guardRows env n c.prop) ++ (← clauses env n cs)

def requirements (n : Nat) (g : SpecFn) (args : List Form) :=
  clauses (supplied g args) n g.requires

def Admitted (p : Schema.Program) (M : Meaning) (g : SpecFn) (xs : List Int) :=
  ∀ c ∈ g.requires, (@mean M p (.given g (xs.map Image.int)) c.prop).yes

variable [M : Meaning] {p : Schema.Program} {v : View} {xs : List Int} {env : Vars}
    {e : Spec} {n : Nat} {a : Form} {rs : Rows} {cs : List Clause} {g : SpecFn}
    {args : List Form}

theorem computed (scope : Matches xs env v) (hit : arithmetic env n e = some a) :
    mean p v e = .int (Form.run xs a) := by
  induction n generalizing e a with
  | zero => contradiction
  | succ n ih =>
    rw [arithmetic.eq_def] at hit
    dsimp only at hit
    split at hit <;> try contradiction
    · exact scope hit
    · obtain ⟨x,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [mean,ok,Option.getD_some,Form.runConst]
    · cases hit; rw [mean,Form.runConst]
    · cases hit; rw [mean,Form.runConst]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨a,ha,rfl⟩ := hit
      rw [mean,ih ha,Image.numInt,Form.runScale,Int.neg_one_mul]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨a,ha,b,hb,ok⟩ := hit
      rw [mean,ih ha,ih hb]
      exact Form.calculated ok xs _

theorem guarded (scope : Matches xs env v) (hit : guardRows env n e = some rs) :
    (mean p v e).yes ↔ Holds xs rs := by
  unfold guardRows at hit
  split at hit <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at hit
  obtain ⟨_,⟨ty,_⟩,a,ha,b,hb,ok⟩ := hit
  rw [mean,ty,computed scope ha,computed scope hb]
  exact predicate ok xs

theorem translated (scope : Matches xs env v) (hit : clauses env n cs = some rs) :
    (∀ c ∈ cs, (mean p v c.prop).yes) ↔ Holds xs rs := by
  induction cs generalizing rs with
  | nil => cases hit; simp [Holds]
  | cons c tail ih =>
    simp only [clauses,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨a,first,b,rest,rfl⟩ := hit
    rw [append,← guarded (p := p) scope first,← ih rest]
    simp

omit M in
theorem exactDomain (p : Schema.Program) (M : Meaning)
    (hit : requirements n g args = some rs) (xs : List Int) :
    Admitted p M g (args.map (Form.run xs)) ↔ Holds xs rs :=
  translated (M := M) (p := p) (supplied_matches xs g args) hit

#print axioms computed
#print axioms guarded
#print axioms translated
#print axioms exactDomain
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
