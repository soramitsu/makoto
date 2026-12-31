import HostTypedMeaningOperands

/-! Check each individual application against the decoded table.
    The operand proof supplies one and the same argument list
    independently of any specification interpretation. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def allowed (p : Schema.Program) (g : Obligation) : Table → Nat → Term → Bool
  | .sum,0,.cons a .nil => bundle p g .word a
  | .service,0,.cons a (.cons i .nil) => bundle p g .byte a && number g i
  | .service,1,.cons a .nil => bundle p g .byte a
  | _,_,_ => false

variable {p : Schema.Program} {m target : Meaning} {g : Obligation} {r : Table}
    {ρ σ : Valuation} {i : Nat} {args : Term}

theorem arguments (facts : Facts p target g ρ) (env : Stable ρ σ)
    (ok : allowed p g r i args = true) :
    ∃ vs, Domain r i vs ∧ ∀ u, (@Term.val u p args σ).children = vs := by
  unfold allowed at ok
  split at ok <;> try contradiction
  · obtain ⟨xs,all,identity⟩ := contents facts env ok
    exact ⟨_,⟨xs,allWithin all,rfl⟩,by simp [identity]⟩
  · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨xs,all,identity⟩ := contents facts env left
    obtain ⟨n,value⟩ := index facts env right
    exact ⟨_,⟨xs,n,allWithin all,rfl⟩,by simp [identity,value]⟩
  · obtain ⟨xs,all,identity⟩ := contents facts env ok
    exact ⟨_,⟨xs,allWithin all,rfl⟩,by simp [identity]⟩

theorem application (defs : accepts p r = true) (law : Follows p m)
    (facts : Facts p target g ρ) (env : Stable ρ σ)
    (bound : i < p.specFns.length) (ok : allowed p g r i args = true) :
    @Term.sem m p (.app i args) σ =
    @Term.sem (interpretation p r) p (.app i args) σ := by
  obtain ⟨vs,domain,identity⟩ := arguments facts env ok
  obtain ⟨one,two⟩ := agrees (m := m) defs law i vs bound domain
  unfold Term.val at identity
  simp only [Term.sem,identity]
  exact Prod.ext one (propext two)

#print axioms arguments
#print axioms application
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
