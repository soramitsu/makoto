import audit.NativeProof.Prelude

namespace NativeProof.RecursiveDomains

/-- Each recursive read in the source body must supply its argument's full
entry predicate and prove descent in the original declaration's rank. -/
abbrev Body (α : Type u) (β : Sort v) (domain : α → Prop) (rank : α → Nat) :=
  (a : α) → ((b : α) → domain b ∧ rank b < rank a → β) → β

def Satisfies (body : Body α β domain rank) (f : α → β) : Prop :=
  ∀ a, f a = body a (fun b _ => f b)

/-- A body can use any return constructor and any number of recursive calls.
Its complete domain-guarded equations determine at most one total interpretation. -/
theorem unique (body : Body α β domain rank) (f g : α → β)
    (hf : Satisfies body f) (hg : Satisfies body g) (a : α) : f a = g a := by
  rw [hf a,hg a]
  apply congrArg (body a)
  funext b allowed
  exact unique body f g hf hg b
termination_by rank a
decreasing_by exact allowed.2

/-- The slice used by a list countdown inherits any pointwise input domain. -/
theorem prefix_domain (s : List Int) (p : Int → Prop)
    (each : ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len s → p (Makoto.Seq.get s i)) :
    ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len (Source.init s) → p (Makoto.Seq.get (Source.init s) i) := by
  intro i lo hi
  rw [Source.prefix_read,if_pos ⟨lo,hi⟩]
  rw [Source.prefix_length] at hi
  exact each i lo (by omega)

end NativeProof.RecursiveDomains
