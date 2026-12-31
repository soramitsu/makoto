import DataEquationSlots

/-! One step of an original specification equation, for arbitrary actual
    arguments and valuations. Formulas and values use different render modes. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def expand (p : Program) (polarity : Bool) (i : Nat) (actual : Term) : Option Term := do
  let f ← p.specFns[i]?
  let xs ← listArgs actual
  guard (xs.length = f.params.length)
  render p (bindings f xs) polarity f.body

variable {p : Program} [m : Meaning] {i : Nat} {actual body : Term}

omit m in
theorem expansion {q : Bool} (ok : expand p q i actual = some body) :
    ∃ f xs, p.specFns[i]? = some f ∧ actual = chain xs ∧ xs.length = f.params.length ∧
      render p (bindings f xs) q f.body = some body := by
  simp only [expand,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨f,index,xs,args,_,len,rendered⟩ := ok
  exact ⟨f,xs,index,chained args,len,rendered⟩

theorem asPredicate (facts : Follows p m) (ρ : Valuation)
    (ok : expand p true i actual = some body) :
    (Term.app i actual).holds p ρ ↔ body.holds p ρ := by
  obtain ⟨f,xs,index,rfl,_,rendered⟩ := expansion ok
  have same := renders f.body (environment (p := p) ρ f xs) rendered
  simp only [Right,if_true] at same
  rw [Term.holdsApp,chainVal]
  exact (facts i f _ index).2.trans same.symm

theorem asValue (facts : Follows p m) (ρ : Valuation)
    (ok : expand p false i actual = some body) :
    (Term.app i actual).val p ρ = body.val p ρ := by
  obtain ⟨f,xs,index,rfl,_,rendered⟩ := expansion ok
  have same := renders f.body (environment (p := p) ρ f xs) rendered
  simp only [Right,Bool.false_eq_true,if_false] at same
  rw [Term.valApp,chainVal]
  exact (facts i f _ index).1.trans same.symm

#print axioms expansion
#print axioms asPredicate
#print axioms asValue
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
