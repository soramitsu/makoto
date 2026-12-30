import DataRankedFinite

/-! Join the finite backward trajectory to forward evaluation on
    nonnegative indices. Only the latter is required to be unique. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {β : Type}

structure Rule (β : Type) where
  base : β
  step : Int → β → β
  finite : FiniteRange fun i => step (.negSucc i)

def forward (r : Rule β) : Nat → β
  | 0 => r.base
  | k+1 => r.step (k+1) (forward r k)

noncomputable def solution (r : Rule β) : Int → β
  | .ofNat n => forward r n
  | .negSucc k => (backward r.finite r.base k).val

def Solves (r : Rule β) (x : Int → β) : Prop :=
  x 0 = r.base ∧ ∀ i, i ≠ 0 → x i = r.step i (x (i-1))

theorem solves (r : Rule β) : Solves r (solution r) := by
  refine ⟨rfl,?_⟩
  intro i nz
  cases i with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ k =>
      rw [show Int.ofNat (k+1) - 1 = Int.ofNat k by change ((k+1 : Nat) : Int) - 1 = k; omega]
      rfl
  | negSucc k => exact recurrence r.finite r.base k

theorem forced {r : Rule β} {x : Int → β} (ok : Solves r x) (k : Nat) :
    x k = forward r k := by
  induction k with
  | zero => exact ok.1
  | succ k ih =>
    rw [ok.2 _ (by omega),show ((k+1 : Nat) : Int) - 1 = k by omega,ih]
    rfl

theorem agree {r : Rule β} {x y : Int → β} (left : Solves r x) (right : Solves r y)
    {i : Int} (nonnegative : 0 ≤ i) : x i = y i := by
  rw [← Int.toNat_of_nonneg nonnegative,forced left,forced right]

#print axioms solves
#print axioms forced
#print axioms agree
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
