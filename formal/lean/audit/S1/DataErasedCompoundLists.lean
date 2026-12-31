import DataErasedCompoundCarriers

/-! Sequence expressions for lemma arguments. These are carrier lemmas.
    The source call still generates index and subrange obligations. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5600000

abbrev Test := Ty → Term → Bool

def sequence (check : Test) (t : Ty) : Term → Bool
  | .nil => true
  | .cons x xs => check t x && check (.Slice t) xs
  | .node _ .list xs => check (.Slice t) xs
  | .fill _ x => check t x
  | .part a _ _ | .loan a _ _ => check (.Slice t) a
  | .splice a _ _ b => check (.Slice t) a && check (.Slice t) b
  | .set _ a _ v => check (.Slice t) a && check t v
  | _ => false

def SoundTest [Meaning] (p : Program) (ρ : Valuation) (check : Test) : Prop :=
  ∀ {ty t}, check ty t = true → Fit p false ty (t.val p ρ)

variable [Meaning] {p : Program} {ρ : Valuation} {ty t : Ty} {check : Test} {a i : Term}

theorem sequenceFit (smaller : SoundTest p ρ check) (layout : cells ty = some t)
    (good : sequence check t a = true) : Fit p false ty (a.val p ρ) := by
  have all : ∀ {x}, check (.Slice t) x = true → ∀ y ∈ (x.val p ρ).children, Fit p false t y :=
    fun h => (contents (ty := .Slice t) rfl (smaller h)).2
  unfold sequence at good
  split at good <;> try contradiction
  · exact list layout (by simp)
  · obtain ⟨x,xs⟩ := Bool.and_eq_true_iff.mp good
    exact list layout (List.forall_mem_cons.mpr ⟨smaller x,all xs⟩)
  · exact list layout (all good)
  · apply list layout
    intro y mem
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    exact smaller good
  · apply list layout
    intro y mem
    exact all good y (List.drop_subset _ _ (List.take_subset _ _ mem))
  · apply list layout
    intro y mem
    exact all good y (List.drop_subset _ _ (List.take_subset _ _ mem))
  · obtain ⟨x,xs⟩ := Bool.and_eq_true_iff.mp good
    apply list layout
    intro y mem
    simp only [List.mem_append] at mem
    rcases mem with (before|middle)|after
    · exact all x y (List.take_subset _ _ before)
    · exact all xs y middle
    exact all x y (List.drop_subset _ _ after)
  · obtain ⟨xs,ok⟩ := Bool.and_eq_true_iff.mp good
    apply list layout
    intro y mem
    unfold Goal.replace at mem
    split at mem
    · rcases List.mem_or_eq_of_mem_set mem with old|rfl
      · exact all xs y old
      exact smaller ok
    exact all xs y mem

theorem reading (layout : (zero p 64 t).isSome = true)
    (base : Fit p false (.Slice t) (a.val p ρ)) :
    Fit p false t ((Term.get t a i).val p ρ) := by
  have other : Fit p false t (Goal.default p t) := by
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp layout
    simpa only [Goal.default,h,Option.getD_some] using zeroFit h
  rw [Term.valGet]
  unfold nth
  split
  · cases hit : (a.val p ρ).children[(i.val p ρ).num.toNat]? with
    | none => exact other
    | some x => exact (contents (ty := .Slice t) rfl base).2 x (List.mem_of_getElem? hit)
  exact other

#print axioms sequenceFit
#print axioms reading
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
