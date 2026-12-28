import StatsConstructor

/-! Exactly the three questions are needed for the constructor fragment.
    The later assumption of the invariant is justified by the first
    question applied to the concrete output. -/
namespace Makoto.S1.Raw.Full.StatsConstructor
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

variable {p : Program} {c : Plan}

def imageOf (c : Plan) : Image := .node .record [.int c.first,.int c.second]

theorem fit (ok : recognize p c.refined = some c.layout) :
    Fit p false (.Struct c.layout.base) (imageOf c) := by
  obtain ⟨_,⟨d,a,b,dd,fs⟩,_⟩ := declared ok
  refine .record dd (by simp [fs]) ?_
  intro k x f someX someF
  rw [fs] at someF
  match k with
  | 0 | 1 => cases someX; cases someF; exact .int (by simp)
  | k+2 => simp at someX

variable [Meaning] {ρ : Valuation}

def AllValid (p : Program) (qs : List Question) : Prop :=
  ∀ q ∈ qs, q.goal.Valid p

theorem initial_iff :
    (∀ h ∈ c.initial, h.holds p ρ) ↔
    ρ (c.binder 0).name = imageOf c ∧ Data.inRange c.layout.word c.first = true ∧
    Data.inRange c.layout.word c.second = true := by
  simp only [Plan.initial,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,Term.holdsEq]
  have made : c.made.val p ρ = imageOf c := rfl
  rw [made]
  change (ρ (c.binder 0).name = imageOf c ∧ _) ↔ _
  exact and_congr_right fun eq => by simp [bounds,bothHolds,rangeHolds,Plan.rep,eq,imageOf]

theorem introduction_iff (ok : recognize p c.refined = some c.layout)
    (r : Data.inRange c.layout.word c.first = true) (s : Data.inRange c.layout.word c.second = true) :
    c.introduction.Valid p ↔ c.second ≤ c.first := by
  constructor
  · intro valid
    have got := valid (fun _ => imageOf c) (by simp [Plan.introduction,Plan.binder,fit ok])
      ((initial_iff).mpr ⟨rfl,r,s⟩)
    exact (invariant_iff (show Sees ((c.rep 0).val p (fun _ => imageOf c)) c.result from
      seenValue c.layout c.first c.second)).mp got
  · intro le ρ _ hs
    exact (invariant_iff (by rw [Plan.rep,Term.valVar,(initial_iff.mp hs).1]; exact seenValue .. :
        Sees ((c.rep 0).val p ρ) (StatsRefinement.value c.layout c.first c.second))).mpr le

theorem validity_iff (ok : recognize p c.refined = some c.layout)
    (r : Data.inRange c.layout.word c.first = true) (s : Data.inRange c.layout.word c.second = true) :
    AllValid p c.questions ↔ c.correct := by
  simp only [AllValid,Plan.questions,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    introduction_iff ok r s,Plan.correct]
  refine and_congr_right fun order => ?_
  constructor
  · rintro ⟨_,post⟩
    let τ : Valuation := fun _ => imageOf c
    have facts : ∀ h ∈ c.finalFacts, h.holds p τ := by
      intro h mem
      rcases List.mem_append.mp mem with one|two
      · exact initial_iff.mpr ⟨rfl,r,s⟩ h one
      simp only [List.mem_cons,List.not_mem_nil,or_false] at two
      rcases two with rfl|rfl
      · exact Eq.refl (imageOf c)
      · exact (condition_iff (t := c.rep 1) (ρ := τ) ok (seenValue c.layout c.first c.second)).mpr ((pair_iff ok).mpr ⟨r,s,order⟩)
    have got := post τ (by simp [Plan.atReturn,τ,Plan.binder,fit ok]) facts
    simpa [Plan.atReturn,Plan.equalities,Plan.rep,τ,imageOf] using got
  · rintro ⟨rEq,sEq⟩
    constructor <;> intro ρ _ hs
    all_goals
      have initial := (initial_iff (c := c) (p := p) (ρ := ρ)).mp
        (fun h mem => hs h (List.mem_append_left _ mem))
      have equal : ρ (c.binder 1).name = ρ (c.binder 0).name :=
        hs ((c.rep 1).eq (c.rep 0)) (List.mem_append_right _ (by simp))
      rw [initial.1] at equal
    · simpa [Plan.atReturn,invariant,Plan.rep,equal,imageOf] using order
    · simp [Plan.atReturn,Plan.equalities,Plan.rep,equal,imageOf,rEq,sEq]

end Makoto.S1.Raw.Full.StatsConstructor
