import DataErasedForall

/-! A proof-only match may omit the wildcard when it tests every
    possible value of an executable Boolean, option or enum slot.
    The simulation at the site supplies the type of the subject. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Choice
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def tags (p : Program) (ty : Ty) (a : Term) (tests : List Term) (n : Nat) : Bool :=
  (List.range n).all fun i => (variantTest p ty a i).any fun t => decide (t ∈ tests)

def finite (p : Program) (ty : Ty) (a : Term) (tests : List Term) : Bool :=
  match ty with
  | .Bool => decide (a.eq .no ∈ tests ∧ a.eq .yes ∈ tests)
  | .Option _ => tags p ty a tests 2
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => tags p ty a tests d.variants.length
    | _ => false
  | _ => false

def complete (p : Program) (f : Func) (σ : Sym) (subject : Spec) (a : Term)
    (tests : List Term) : Bool :=
  match subject.kind with
  | .Local l =>
    decide ((σ.cur[l]?).join = some a) &&
      f.locals[l]?.any (fun d => decide (d.ty = subject.ty)) &&
      finite p subject.ty a tests
  | _ => false

variable [Meaning] {p : Program} {f : Func} {σ : Sym} {ρ : Valuation} {ℓ : Nat → Nat}
    {s : Store} {ty : Ty} {a : Term} {tests : List Term} {subject : Spec}

theorem tagHit {n k : Nat} (ok : tags p ty a tests n = true)
    (fit : Fit p true ty (a.val p ρ)) (low : k < n) (hit : (a.val p ρ).index = some k) :
    ∃ t ∈ tests, t.holds p ρ := by
  have seen := List.all_eq_true.mp ok k (List.mem_range.mpr low)
  cases found : variantTest p ty a k with
  | none => simp [found] at seen
  | some t => exact ⟨t,by simpa [found] using seen,(variantRight found fit).mpr hit⟩

theorem selected (ok : finite p ty a tests = true) (fit : Fit p true ty (a.val p ρ)) :
    ∃ t ∈ tests, t.holds p ρ := by
  have byTag := fun {n k} (tagsOk : tags p ty a tests n = true) =>
    tagHit (k := k) tagsOk fit
  generalize value : a.val p ρ = d at fit byTag
  cases fit with
  | @bool b =>
    simp only [finite,decide_eq_true_eq] at ok
    cases b
    · exact ⟨_,ok.1,by simp [value]⟩
    · exact ⟨_,ok.2,by simp [value]⟩
  | none => exact byTag (k := 0) (n := 2) ok (by decide) rfl
  | some => exact byTag (k := 1) (n := 2) ok (by decide) rfl
  | variant found low _ _ =>
    simp only [finite,found] at ok
    exact byTag ok low rfl
  | _ => contradiction

theorem coveredSlot (ok : complete p f σ subject a tests = true) (h : Holds p f ℓ ρ σ s) :
    ∃ t ∈ tests, t.holds p ρ := by
  unfold complete at ok
  split at ok <;> try contradiction
  rename_i l _
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨read,same⟩,all⟩ := ok
  obtain ⟨_,_,decl,_,fit,_⟩ := h.sim l a read
  rw [decl] at same
  rw [← show _ = subject.ty by simpa using same] at all
  exact selected all fit

#print axioms tagHit
#print axioms selected
#print axioms coveredSlot
end Makoto.S1.Raw.Full.Goal.Erased.Choice
