import HostTypedSpecInfer

/-! Every successful recursive check has the required representation
    at every scope-respecting view of the actual parameters and result. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {γ : Scope} {f : Func} {args : List Value} {st : Store} {x y : Image}
    {sp : Span} {z : Binder}

theorem matched (ty : e.ty = .Option (.Int w)) (binder : z.ty = .Int w)
    (yes : a.ty = t) (no : b.ty = t) (scrutinee : Sound p m γ e)
    (left : Sound p m (γ.bind z.id z.ty) a) (right : Sound p m γ b)
    (valid : Fits p γ view) :
    Rep p t (@mean m p view ⟨.Match e (optionArms z a b),t,sp⟩) := by
  rcases matchesOption (z:=z) (a:=a) (b:=b) (t:=t) (sp:=sp) ty scrutinee valid with
    ⟨_,eq⟩ | ⟨n,_,_,eq⟩
  · rw [eq,← no]
    exact right _ valid
  rw [eq,← yes]
  rw [binder] at left
  exact left _ (bound valid (t:=.Int w) ⟨n,rfl⟩)

theorem nodeSound {child : Test}
    (defs : accepts p r = true)
    (ih : ∀ η c, child η c = true → Sound p (interpretation p r) η c)
    (ok : node p r child γ e = true) : Sound p (interpretation p r) γ e := by
  letI : Meaning := interpretation p r
  intro view fits
  unfold node at ok
  split at ok <;> try contradiction
  all_goals try subst e
  all_goals try simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  · rw [mean]
    exact fits.cur _ _ ok
  · rw [mean]
    exact fits.bound _ _ ok
  · rw [mean]
    exact fits.result _ ok
  · obtain ⟨rfl,checked⟩ := ok
    rw [mean]
    exact ih _ _ checked _ (saved fits)
  · rw [mean]
    exact integer ok.1 _
  · rw [mean]
    exact ⟨_,rfl⟩
  · rw [mean]
    exact intOf ok.1 (ih _ _ ok.2 _ fits)
  · rw [mean]
    exact flag _
  · rw [mean]
    exact (computed ok.1.1 (ih _ _ ok.1.2 _ fits) (ih _ _ ok.2 _ fits)).1
  · rw [mean]
    exact ⟨_,rfl⟩
  · rw [mean]
    obtain ⟨n,val,_⟩ := projected ok.1 (ih _ _ ok.2 _ fits)
    rw [val]
    exact ⟨n,rfl⟩
  · rw [mean]
    obtain ⟨xs,eq,_⟩ := viewed ok.1 (ih _ _ ok.2 _ fits)
    exact ⟨xs,eq⟩
  · rw [mean]
    exact ⟨_,rfl⟩
  · rw [mean]
    exact (by
      have list := ih _ _ ok.1.2 _ fits
      rw [ok.1.1.2.1] at list
      obtain ⟨xs,source⟩ := list
      rw [source,seqGet ok.1.1.1]
      exact integer ok.1.1.1 _)
  · rw [mean]
    exact application defs ok.1 (count ..)
  · obtain ⟨⟨⟨⟨_,yes,no⟩,_⟩,left⟩,right⟩ := ok
    rw [mean,either]
    split
    · have typed := ih _ _ left _ fits
      rw [yes] at typed
      exact typed
    have typed := ih _ _ right _ fits
    rw [no] at typed
    exact typed
  · obtain ⟨⟨⟨val,body⟩,one⟩,two⟩ := ok
    rw [mean]
    have set := ih _ _ one _ fits
    rw [val] at set
    have done := ih _ _ two _ (bound fits set)
    rw [body] at done
    exact done
  · rw [mean]
    exact flag _
  · obtain ⟨⟨⟨⟨ty,yes,no⟩,scrutinee⟩,left⟩,right⟩ := ok
    exact matched ty rfl yes no (ih _ _ scrutinee) (ih _ _ left) (ih _ _ right) fits

theorem sound (defs : accepts p r = true) (ok : infer p r i γ e = true) :
    Sound p (interpretation p r) γ e := by
  induction i generalizing γ e with
  | zero => contradiction
  | succ n ih => exact nodeSound defs (fun _ _ => ih) ok

#print axioms sound
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
