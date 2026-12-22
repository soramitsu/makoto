import BlendNestedReach

/-! Reach a chosen loop cut by extending a model of its entire prefix.
The fresh arrays range independently. Every uncut root keeps its
contents. Positive and zero cut values use the same construction. -/
namespace Makoto.S1.Blend.Nested
open Projection
open Forest (Cursor Piece)
open Multi (Cell Fills fills_append fills_cons scalar)
open Chain (pick)
open Cross (Vars Facts)

variable {q : Shape} {high : Bool} {k n : Nat} {a : Cut} {body : Code} {p : Piece}
  {hs : Facts} {frozen : List Pin} {hist : List Test} {f g : Paint}

def Arrive (q : Shape) (high : Bool) (f : Paint) (a : Cut) (k n : Nat) (hs : Facts) :=
  ∀ xs : List Cell, ∃ ρ, Fills ρ (a.r+2) xs ∧ Inputs q high ρ ∧ ρ.ints a.parent = ↑k ∧
    Painted ρ f q.sizes a.root ∧ ρ.ints a.r = ↑n ∧
    ∀ v ≥ a.r+2, Holds (pick ρ v) (hs ++ a.cut (decide (n > 0)))

theorem Reach.cut (bound : q.Bounded) (eq : a.ns = q.sizes) (lim : a.cap < 2^64)
    (le : n ≤ a.cap) (pre : Reach q high g a.s a.parent k hs)
    (same : ∀ j, j < q.sizes.length → j ∉ a.js → g j = f j) :
    Arrive q high f a k n hs := by
  intro xs
  obtain ⟨τ,lay,inp,idx,roots,ready⟩ := pre (values a.toCut q high f n ++ xs)
  obtain ⟨slots,tail⟩ := fills_append.mp lay
  rw [width] at tail
  have retained : ∀ j, j < q.sizes.length → j ∉ a.js →
      τ.lists (a.s.root j) = image f q.sizes j := by
    intro j hj off
    simp only [roots j hj,image,same j hj off]
  have m := model (a := a.toCut) eq bound le lim inp retained slots
  refine ⟨τ,tail,inp,idx,(m 0).2.1,(m 0).2.2,?_⟩
  intro v later
  exact holds_append.mpr ⟨ready v (by unfold Dispatch.Cut.r at later; omega),(m v).1⟩

theorem Flexible.recolor (bound : q.Bounded) (eq : a.ns = q.sizes) (lim : a.cap < 2^64)
    (js : a.js = cuts q.sizes.length body) (le : n ≤ a.cap)
    (pre : Flexible q high frozen hist a.s a.parent k hs) :
    ∃ old, Agree old k hist ∧ ∀ f,
      Agree f k (retain hist body.writes) →
      (∀ p ∈ keep frozen body, f p.root (p.address high) = old p.root (p.address high)) →
      Arrive q high f a k n hs := by
  obtain ⟨old,ok,access⟩ := pre
  refine ⟨old,ok,?_⟩
  intro f ag same
  let g : Paint := fun j => if body.writes j then old j else f j
  have prior : Agree g k hist := by
    intro p mem
    unfold g
    split
    · exact ok p mem
    · rename_i off
      exact ag p (List.mem_filter.mpr ⟨mem,by simp [off]⟩)
  have locked : ∀ p ∈ frozen, g p.root (p.address high) = old p.root (p.address high) := by
    intro j mem
    unfold g
    split
    · rfl
    rename_i off
    exact same j (List.mem_filter.mpr ⟨mem,by simp [off]⟩)
  apply (access g prior locked).cut bound eq lim le
  intro j hj off
  have h : body.writes j ≠ true := fun hit => off (js.symm ▸ mem_cuts.mpr ⟨hj,hit⟩)
  simp [g,h]

theorem Flexible.exit (bound : q.Bounded) (eq : a.ns = q.sizes) (lim : a.cap < 2^64)
    (js : a.js = cuts q.sizes.length body)
    (pre : Flexible q high frozen hist a.s a.parent k hs) :
    Flexible q high (keep frozen body) (retain hist body.writes)
      (a.outside p) a.parent k (hs ++ a.cut false) := by
  obtain ⟨old,ok,access⟩ := pre.recolor bound eq lim js (Nat.zero_le _)
  refine ⟨old,ok.keep _,?_⟩
  intro f ag same xs
  obtain ⟨τ,lay,inp,idx,roots,_,facts⟩ := access f ag same xs
  exact ⟨τ,lay,inp,idx,roots,facts⟩

theorem entry_bound (eq : a.ns = q.sizes) (bound : q.Bounded)
    (pre : Flexible q true frozen hist a.s a.parent k hs)
    (good : ∀ τ, Holds τ (hs ++ a.init) → (Cross.less a.s.base a.cap).eval τ 0) :
    seed a.second q.l q.m ≤ a.cap := by
  obtain ⟨_,access⟩ := pre.one
  obtain ⟨τ,lay,inputs,_,_,ready⟩ := access [scalar (seed a.second q.l q.m)]
  have val : τ.ints a.s.base = ↑(seed a.second q.l q.m) := (fills_cons.mp lay).1.1
  have proof := good _ (holds_append.mpr
    ⟨ready _ (Nat.le_refl _),init_ok (a := a.toCut) eq bound inputs val _⟩)
  change τ.ints a.s.base ≤ ↑a.cap at proof
  rwa [val,Int.ofNat_le] at proof

end Makoto.S1.Blend.Nested
