import DataRankedPhaseSearch

/-! The phase search is complete for this scanner. No phase hints
    are required. The result is componentwise least among all passing
    schedules at the same levels, parameter choices and scan depth. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Search

variable {p : Program} {u : Plan} {a : Nat → Nat} {i n k : Nat}

theorem stable (within : k ≤ p.specFns.length) (low : rounds p u n k i < k) :
    ready p u n (rounds p u n k) i = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [step] at low
    split at low
    next now =>
      apply transfer _ now
      intro j lt
      have prior := bounded p u n k i
      have before := bounded p u n k j
      have less : rounds p u n k j < k := by omega
      rw [step,step,if_pos (ih (by omega) less),if_pos now]
      exact lt
    next => omega

theorem least (ok : check p ⟨u,a⟩ n = true) (within : k ≤ p.specFns.length) (i : Nat) :
    rounds p u n k i ≤ min p.specFns.length (a i) := by
  induction k generalizing i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [step]
    split
    · exact ih (by omega) _
    next failed =>
      apply Nat.le_of_not_lt
      intro tooHigh
      have here := ih (by omega) i
      have pending : k ≤ rounds p u n k i :=
        Nat.le_of_not_lt fun lt => failed (stable (by omega) lt)
      apply failed
      apply transfer _ (all.mp ok i)
      intro j lt
      have before := ih (by omega) j
      omega

def infer (p : Program) (u : Plan) (n : Nat) : Schedule :=
  ⟨u,rounds p u n p.specFns.length⟩

theorem complete (ok : check p ⟨u,a⟩ n = true) : check p (infer p u n) n = true := by
  apply all.mpr
  intro i
  by_cases low : rounds p u n p.specFns.length i < p.specFns.length
  · exact stable (Nat.le_refl _) low
  apply transfer _ (all.mp ok i)
  intro j lt
  have before := least ok (Nat.le_refl _) j
  omega

theorem exactSearch : check p (infer p u n) n = true ↔ ∃ a, check p ⟨u,a⟩ n = true :=
  ⟨fun ok => ⟨_,ok⟩,fun ⟨_,ok⟩ => complete ok⟩

theorem minimum (ok : check p ⟨u,a⟩ n = true) (i : Nat) :
    (infer p u n).phase i ≤ phase p ⟨u,a⟩ i :=
  least ok (Nat.le_refl _) i

#print axioms stable
#print axioms least
#print axioms complete
#print axioms exactSearch
#print axioms minimum
end Search
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
