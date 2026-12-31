import DataEquationApply

/-! Follow both heads independently. Only an actual common term
    justifies closing an equality or equivalence. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def forms (p : Program) (mode : Bool) : Nat → Term → List Term
  | 0,a => [a]
  | n+1,a =>
    a :: match a with
    | .app i xs => match expand p mode i xs with
      | some t => forms p mode n t
      | none => []
    | _ => []

def meetAt (p : Program) (mode : Bool) (n : Nat) (a b : Term) :=
  let others := forms p mode n b
  (forms p mode n a).any fun t => decide (t ∈ others)

variable {p : Program} [m : Meaning] {n : Nat} {a b t : Term}

theorem holds (facts : Follows p m) (ρ : Valuation) (member : t ∈ forms p true n a) :
    a.holds p ρ ↔ t.holds p ρ := by
  induction n generalizing a with
  | zero => simp only [forms,List.mem_singleton] at member; rw [member]
  | succ n ih =>
    simp only [forms,List.mem_cons] at member
    rcases member with rfl | rest
    · rfl
    split at rest
    · split at rest
      · rename_i h
        exact (asPredicate facts ρ h).trans (ih rest)
      · contradiction
    · contradiction

theorem value (facts : Follows p m) (ρ : Valuation) (member : t ∈ forms p false n a) :
    a.val p ρ = t.val p ρ := by
  induction n generalizing a with
  | zero => simp only [forms,List.mem_singleton] at member; rw [member]
  | succ n ih =>
    simp only [forms,List.mem_cons] at member
    rcases member with rfl | rest
    · rfl
    split at rest
    · split at rest
      · rename_i h
        exact (asValue facts ρ h).trans (ih rest)
      · contradiction
    · contradiction

theorem equivalent (facts : Follows p m) (ρ : Valuation) (ok : meetAt p true n a b = true) :
    a.holds p ρ ↔ b.holds p ρ := by
  simp only [meetAt,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨t,x,y⟩ := ok
  exact (holds facts ρ x).trans (holds facts ρ y).symm

theorem equal (facts : Follows p m) (ρ : Valuation) (ok : meetAt p false n a b = true) :
    a.val p ρ = b.val p ρ := by
  simp only [meetAt,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨t,x,y⟩ := ok
  exact (value facts ρ x).trans (value facts ρ y).symm

#print axioms holds
#print axioms value
#print axioms equivalent
#print axioms equal
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
