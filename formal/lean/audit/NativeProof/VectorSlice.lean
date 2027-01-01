import Makoto.V2

/-!
The vector slice profile strengthens just the conclusion. Its endpoints
are mathematical integers, and its sequence is the original projection.
No vector well-formedness or capacity invariant is needed.
-/
namespace NativeProof.VectorSlice
open Makoto.Seq Makoto.V2

variable {α : Type}

theorem width (v : Vec α) (lo hi : Int) (h : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ len v.elems) :
    len (list_slice v.elems lo hi) = hi - lo := by
  simp only [len, list_slice, List.length_take, List.length_drop] at *
  omega

theorem nonempty (v : Vec α) (lo hi : Int) (h : 0 ≤ lo ∧ lo < hi ∧ hi ≤ len v.elems) :
    len (list_slice v.elems lo hi) > 0 := by
  rw [width v lo hi ⟨h.1, by omega, h.2.2⟩]
  omega

/-- Lifted from the claim template of the rule by lowering.sh vector_slice. -/
def production (v : Vec Int) (lo hi : Int) : Prop :=
  ((0 ≤ lo) ∧ ((lo < hi) ∧ (hi ≤ len v.elems)))

/-- Context preservation for an arbitrary domain of valuations. The same
    three values must denote the outer binders on both sides. -/
theorem strengthen {ρ : Type} (premises : ρ → Prop) (v : ρ → Vec Int) (lo hi : ρ → Int)
    (checked : ∀ s, premises s → production (v s) (lo s) (hi s)) :
    ∀ s, premises s → len (list_slice (v s).elems (lo s) (hi s)) > 0 :=
  fun s ok => nonempty _ _ _ (checked s ok)

/-- Omitting each of the three endpoint tests can admit an empty result.
    Capacity in particular cannot substitute for the number of elements. -/
theorem controls :
    (∃ (v : Vec Int) (lo hi : Int), lo < hi ∧ hi ≤ len v.elems ∧
      len (list_slice v.elems lo hi) = 0) ∧
    (∃ (v : Vec Int) (lo hi : Int), 0 ≤ lo ∧ hi ≤ len v.elems ∧
      len (list_slice v.elems lo hi) = 0) ∧
    (∃ (v : Vec Int) (lo hi : Int), 0 ≤ lo ∧ lo < hi ∧ hi ≤ v.cap ∧
      len (list_slice v.elems lo hi) = 0) :=
  ⟨⟨⟨[], 0⟩, -1, 0, by decide⟩, ⟨⟨[6], 1⟩, 0, 0, by decide⟩, ⟨⟨[6], 2⟩, 1, 2, by decide⟩⟩

end NativeProof.VectorSlice
