import DataRankedLeast

/-! An assignment of truth values must also give the correct images
    at every function. Group calls read only the truth judgment,
    so filling the image from its body preserves that body. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Positive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

@[reducible] noncomputable def model (p : Program) (group : Nat → Bool) (b : Meaning) : Meaning :=
  let q := least (apply p group b)
  ⟨value p group b q,@Meaning.truth (input group b q)⟩

variable {p : Program} {group later : Nat → Bool}

theorem keeps (p : Program) (group : Nat → Bool) (b : Meaning) :
    Same (model p group b) b (Extend.rest group) := by
  intro i hit
  have miss : group i = false := by simpa [Extend.rest] using hit
  constructor
  · funext xs
    change value p group b _ i xs = _
    rw [value,if_neg (by simp [miss])]
  · exact if_neg (by simp [miss])

theorem solved (ok : check p group later = true) (b : Meaning) :
    Extend.Holds p group (model p group b) := by
  let q := least (apply p group b)
  have same : Same (model p group b) (input group b q) (prior p group later) := by
    intro i hit
    simp [prior] at hit
    have agree := keeps p group b i (by simp [Extend.rest,hit.1.2])
    exact ⟨agree.1,rfl⟩
  intro i f xs hit take
  have eq := equal (p := p) same (fun _ _ => rfl) _ (.given f xs) (row ok hit take)
  have step : value p group b q i xs = @mean (input group b q) p (.given f xs) f.body := by
    simp [value,take,Helpers.eval,hit]
  rw [eq]
  refine ⟨step,?_⟩
  change (if group i then q i else @Meaning.truth b i) xs ↔ _
  rw [if_pos take,← step]
  exact iff_of_eq (congrFun (congrFun (equation ok b).symm i) xs)

theorem leastTruth (ok : check p group later = true) (b N : Meaning)
    (priorEq : Same b N (prior p group later)) (sat : Extend.Holds p group N) :
    Incl group (model p group b) N := by
  let ext := fun i => if group i then @Meaning.truth N i else fun _ => True
  have same : Same (input group b ext) N (prior p group later) := by
    intro i h
    obtain ⟨a,t⟩ := priorEq i h
    simp [prior] at h
    exact ⟨a,(if_neg (by simp [h.1.2])).trans t⟩
  have agree : ∀ i, group i = true → @Meaning.truth (input group b ext) i = @Meaning.truth N i := by
    intro i hit
    change (if group i then ext i else @Meaning.truth b i) = _
    simp [ext,hit]
  have pre : Below (apply p group b ext) ext := by
    intro i xs h
    cases take : group i with
    | false => simp [ext,take]
    | true =>
      simp only [ext,take,if_true]
      cases hit : p.specFns[i]? with
      | none => simp [apply,value,take,Helpers.eval,hit,Image.yes,Image.unit,Image.bool] at h
      | some f =>
        have eq := equal (p := p) same agree _ (.given f xs) (row ok hit take)
        apply (sat i f xs hit take).2.mpr
        simpa [apply,value,take,Helpers.eval,hit,eq] using h
  intro i hit xs h
  change (if group i then least (apply p group b) i else @Meaning.truth b i) xs at h
  rw [if_pos hit] at h
  simpa [ext,hit] using h ext pre

#print axioms keeps
#print axioms solved
#print axioms leastTruth
end Makoto.S1.Raw.Full.Goal.Ranked.Positive
