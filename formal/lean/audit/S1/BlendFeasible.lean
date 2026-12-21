import BlendSyntax

/-! A single byte can meet the retained tests of its cell and the new
comparison exactly when the guard permits that outcome. Other cells and
discarded versions contribute no constraints to this local test. -/
namespace Makoto.S1.Blend

def Agrees (hist : List Test) (r o : Nat) (v : Int) :=
  Ty.u8.Fits v ∧ ∀ p ∈ hist, p.r = r → p.o = o → decide (v < p.t) = p.side

-- Clamp an existing witness to the closest value on the desired
-- side. The strict upper bound makes equality a false outcome.
theorem allows_iff {hist : List Test} {r o t : Nat} {y : Bool}
    (prior : ∃ v, Agrees hist r o v) (low : 0 < t) (high : t < 256) :
    allows hist r o t y = true ↔ ∃ v, Agrees hist r o v ∧ decide (v < t) = y := by
  constructor
  · intro h
    obtain ⟨v,fit,prev⟩ := prior
    change 0 ≤ v ∧ v ≤ 255 at fit
    let w := if y then min v (↑t-1) else max v (↑t)
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · change 0 ≤ w ∧ w ≤ 255
      unfold w
      split <;> omega
    · intro p mem root offset
      have old := prev p mem root offset
      have allowed := List.all_eq_true.mp h p mem
      cases side : p.side <;> cases y <;>
        simp [root,offset,side,w] at old allowed ⊢ <;> omega
    · cases y <;> simp [w] <;> omega
  rintro ⟨v,⟨_,prev⟩,current⟩
  exact allows_of prev current

namespace Controls

private def pinned (t : Nat) : List Test := [⟨0,1,t,false⟩,⟨0,1,t+1,true⟩]

theorem thresholds :
    allows (pinned 17) 0 1 17 true = false ∧ allows (pinned 17) 0 1 17 false = true ∧
    allows (pinned 17) 0 1 18 true = true ∧ allows (pinned 17) 0 1 18 false = false ∧
    allows (pinned 17) 1 1 17 true = true ∧ allows (pinned 17) 0 2 18 false = true ∧
    allows (retain (pinned 17) (· == 0)) 0 1 17 true = true ∧
    allows [⟨0,1,1,true⟩] 0 1 1 false = false ∧
    allows [⟨0,1,255,false⟩] 0 1 255 true = false := by
  decide +kernel

end Controls
end Makoto.S1.Blend
