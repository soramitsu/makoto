import DataRankedIndependent

/-! Integer equations can have infinite call chains outside the
    precondition. A finite supply of nonzero digits gives existence.
    Any nonzero difference between two answers would strictly shrink
    along the chain, giving uniqueness even if no base is reached. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Radix
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Rule (α : Type) where
  next : α → α
  stop : α → Prop
  digit : α → Int
  base : α → Int
  left : α → Nat
  decreases : ∀ a, 0 < left a → left (next a) < left a
  empty : ∀ a, left a = 0 → left (next a) = 0 ∧ digit a = 0

variable {α : Type} {r : Rule α} {x y : α → Int}

open Classical in
def Solves (r : Rule α) (x : α → Int) : Prop :=
  ∀ a, x a = if r.stop a then 0 else r.digit a + r.base a * x (r.next a)

open Classical in
noncomputable def answer (r : Rule α) (a : α) : Int :=
  if _pos : 0 < r.left a then
    if r.stop a then 0 else r.digit a + r.base a * answer r (r.next a)
  else 0
termination_by r.left a
decreasing_by exact r.decreases a _pos

theorem solves (r : Rule α) : Solves r (answer r) := by
  intro a
  rw [answer]
  split
  · rfl
  · rename_i no
    obtain ⟨out,zero⟩ := r.empty a (by omega)
    rw [answer,dif_neg (by omega),zero]
    simp

theorem unique (large : ∀ a, 1 < (r.base a).natAbs)
    (left : Solves r x) (right : Solves r y) (a : α) : x a = y a := by
  apply Classical.byContradiction
  intro different
  have diff : x a - y a = r.base a * (x (r.next a) - y (r.next a)) := by
    have l := left a
    have h := right a
    by_cases stop : r.stop a
    · rw [if_pos stop] at l h
      exact False.elim (different (l.trans h.symm))
    · rw [if_neg stop] at l h
      rw [l,h,Int.mul_sub]
      omega
  have next : x (r.next a) ≠ y (r.next a) := by
    intro eq
    rw [eq,Int.sub_self,Int.mul_zero] at diff
    omega
  exact next (unique large left right (r.next a))
termination_by (x a - y a).natAbs
decreasing_by
  rw [diff,Int.natAbs_mul]
  have pos : 0 < (x (r.next a) - y (r.next a)).natAbs :=
    Int.natAbs_pos.mpr (by omega)
  simpa using Nat.mul_lt_mul_of_pos_right (large a) pos

#print axioms solves
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked.Radix
