import HostTypedSymbolicContext
import HostTypedSymbolicLaw

/-! At a generated application, prove the callee domain using the
    actual first operand and hypotheses. Evaluate all arguments
    against the same original valuation and apply the induction law. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def permitted (hs : List Term) : Term → Bool
  | .cons a _ => nonnegative hs a
  | _ => false

def gather (work : Term → Option Form) : Term → Option (List Form)
  | .nil => some []
  | .cons a rest => do return (← work a) :: (← gather work rest)
  | _ => none

def invoke (p : Schema.Program) (t : Table) (i : Nat) (forms : List Form) : Option Form := do
  let g ← p.specFns[i]?
  let f ← t[i]?
  guard (Driver.signature g forms.length)
  return f.apply forms

def Exact (p : Schema.Program) (M : Meaning) (ρ : Valuation)
    (xs : List Int) (work : Term → Option Form) :=
  ∀ {a f}, work a = some f → @Term.val M p a ρ = .int (Form.run xs f)

variable [M : Meaning] {p : Schema.Program} {u : Groups.Scheme} {t : Table} {xs : List Int}
    {i n : Nat} {work : Term → Option Form} {a : Term} {ρ : Valuation} {hs : List Term}
    {forms : List Form} {f : Form}

theorem gathered (ih : Exact p M ρ xs work) (ok : gather work a = some forms) :
    (a.val p ρ).children = (forms.map (Form.run xs)).map Image.int := by
  induction a generalizing forms <;> try contradiction
  case nil => cases ok; rfl
  case cons x y _ next =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,hb,bs,rest,rfl⟩ := ok
    rw [Term.valCons,Image.childrenNode,ih hb,next rest,List.map_cons,List.map_cons]

theorem invoked (all : ∀ c, Law p t M c) (facts : ∀ h ∈ hs, h.holds p ρ)
    (admissible : permitted hs a = true) (ih : Exact p M ρ xs work)
    (args : gather work a = some forms) (hit : invoke p t i forms = some f) :
    (Term.app i a).val p ρ = .int (Form.run xs f) := by
  simp only [invoke,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨g,idx,summary,row,_,sig,rfl⟩ := hit
  rw [Term.valApp,gathered ih args,Form.substitution]
  refine all (i,(forms.map (Form.run xs)).map Image.int) rfl idx row (by simpa only [List.length_map] using sig) ?_
  cases a <;> try contradiction
  case cons x y =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at args
    obtain ⟨a,ha,bs,_,rfl⟩ := args
    have ok : 0 ≤ (x.val p ρ).num := lower facts admissible
    rw [ih ha,Image.numInt] at ok
    exact ok

#print axioms gathered
#print axioms invoked
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
