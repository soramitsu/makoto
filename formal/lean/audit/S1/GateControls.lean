import GateBounds

/- Counterexamples to removing any one premise from the *reduced* kernels.
   The other hypotheses of the full Ukehi rows are not assumed here. -/
namespace Makoto.S1.GateBounds.Controls
set_option autoImplicit false

def first (drop : Nat) (v1 v3 v5 : List Int) : Prop :=
  (drop = 2 ∨ Seq.len v1 = 1) ∧
  (drop = 6 ∨ Seq.len v3 = Seq.len v1) ∧
  (drop = 12 ∨ v5 = v3) ∧
  ¬ 0 < Seq.len v5

def last (drop : Nat) (v1 v3 v5 : List Int) (v16 : Int) (v17 : List Int) : Prop :=
  (drop = 2 ∨ Seq.len v1 = 1) ∧
  (drop = 3 ∨ v16 = 0 ∨ v16 = 1) ∧
  (drop = 8 ∨ (v16 = 1 → Seq.len v3 = Seq.len v1)) ∧
  (drop = 14 ∨ (v16 = 1 → v5 = v3)) ∧
  (drop = 32 ∨ (v16 = 0 → v17 = v1)) ∧
  (drop = 33 ∨ (v16 = 1 → v17 = v5)) ∧
  ¬ 0 < Seq.len v17

theorem negativeS6 :
    first 2 [] [] [] ∧
    first 6 [0] [] [] ∧
    first 12 [0] [0] [] := by
  unfold first
  decide

theorem negativeS13 :
    last 2 [] [] [] 0 [] ∧
    last 3 [0] [] [] 2 [] ∧
    last 8 [0] [] [] 1 [] ∧
    last 14 [0] [0] [] 1 [] ∧
    last 32 [0] [] [] 0 [] ∧
    last 33 [0] [0] [0] 1 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold last <;> decide

#print axioms negativeS6
#print axioms negativeS13
end Makoto.S1.GateBounds.Controls
