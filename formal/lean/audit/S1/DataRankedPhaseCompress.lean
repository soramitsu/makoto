import DataRankedPhaseSynthesis

/-! Compress arbitrary natural declaration levels by counting the
    strictly earlier declarations. Every call from one declared
    function to another keeps both its order and its ties. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Synthesis

def Keyed (p : Program) (u : Plan) : Prop :=
  ∀ i f, p.specFns[i]? = some f → u.key i ∈ keys f

def earlier (n : Nat) (u : Plan) (i : Nat) :=
  (List.range n).filter (fun j => decide (u.level j < u.level i))

def compress (p : Program) (u : Plan) : Plan :=
  let n := p.specFns.length
  ⟨fun i => if i < n then (earlier n u i).length else 0,
   fun i => if i < n then u.key i else 0⟩

variable {p : Program} {u : Plan} {i j n : Nat}

theorem fits (u : Plan) (hi : i < n) : (earlier n u i).length < n := by
  unfold earlier
  suffices (earlier n u i).length < (List.range n).length by simpa using this
  unfold earlier
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro full
  have lt := List.length_filter_eq_length_iff.mp full i (List.mem_range.mpr hi)
  exact (Nat.lt_irrefl _) (of_decide_eq_true lt)

theorem compresses (ok : Keyed p u) : Eligible p (compress p u) := by
  intro i
  cases slot : p.specFns[i]? with
  | none => simp [compress,Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp slot)]
  | some f =>
    have hi := (List.getElem?_eq_some_iff.mp slot).choose
    simp only [compress,if_pos hi]
    exact ⟨fits u hi,ok _ _ slot⟩

theorem shorter (hj : j < n) (lt : u.level j < u.level i) :
    (earlier n u j).length < (earlier n u i).length := by
  have filter : earlier n u j = (earlier n u i).filter (fun k => decide (u.level k < u.level j)) := by
    unfold earlier
    rw [List.filter_filter]
    apply congrArg (fun f => (List.range n).filter f)
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have mem : j ∈ earlier n u i := List.mem_filter.mpr ⟨List.mem_range.mpr hj,decide_eq_true lt⟩
  rw [filter]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro full
  have self := List.length_filter_eq_length_iff.mp full _ mem
  exact (Nat.lt_irrefl _) (of_decide_eq_true self)

theorem compared (u : Plan) (hi : i < p.specFns.length) (hj : j < p.specFns.length) :
    ((compress p u).level j < (compress p u).level i ↔ u.level j < u.level i) ∧
    ((compress p u).level j = (compress p u).level i ↔ u.level j = u.level i) := by
  simp only [compress,if_pos hi,if_pos hj]
  rcases Nat.lt_trichotomy (u.level j) (u.level i) with lt | eq | gt
  · have := shorter hj lt
    omega
  · have same : earlier p.specFns.length u j = earlier p.specFns.length u i := by
      simp only [earlier,eq]
    rw [same,eq]
    simp
  have := shorter hi gt
  omega

theorem priorEq (u : Plan) (hi : i < p.specFns.length) :
    prior p (compress p u) i = prior p u i := by
  funext j
  by_cases hj : j < p.specFns.length
  · simp [prior,hj,(compared u hi hj).1]
  simp [prior,hj]

theorem descendsEq (u : Plan) (hi : i < p.specFns.length) :
    descends p (compress p u) i = descends p u i := by
  funext j small args
  by_cases hj : j < p.specFns.length
  · apply Bool.eq_iff_iff.mpr
    simp only [descends,Bool.and_eq_true,beq_iff_eq,(compared u hi hj).2]
    simp only [compress,if_pos hi,if_pos hj]
  simp [descends,List.getElem?_eq_none (Nat.le_of_not_gt hj)]

theorem forwardEq (u : Plan) (a : Nat → Nat) (hi : i < p.specFns.length) :
    forward p ⟨compress p u,a⟩ i = forward p ⟨u,a⟩ i := by
  funext j args
  by_cases hj : j < p.specFns.length
  · apply Bool.eq_iff_iff.mpr
    simp only [forward,phase,Bool.and_eq_true,beq_iff_eq,(compared u hi hj).2]
    simp only [compress,if_pos hi,if_pos hj]
    rfl
  simp [forward,List.getElem?_eq_none (Nat.le_of_not_gt hj)]

#print axioms fits
#print axioms compresses
#print axioms shorter
#print axioms compared
#print axioms priorEq
#print axioms descendsEq
#print axioms forwardEq
end Synthesis
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
