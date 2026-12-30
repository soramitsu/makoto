import DataRankedMeaning

/-! A recurrence over integer indices need not have a unique global
    solution. Above zero it determines values by forward substitution.
    Below zero a right inverse and a choice of value at minus one
    extend it to a total solution. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Chain
set_option autoImplicit false

variable {α β : Type}

structure Rule (α β : Type) where
  base : α → β
  advance : α → Int → α
  combine : α → Int → β → β
  allowed : β → Prop
  inverse : α → Nat → β → β
  fixed : ∀ s k, advance s (.negSucc k) = s
  closed : ∀ s k y, allowed y → allowed (inverse s k y)
  right : ∀ s k y, allowed y → combine s (.negSucc k) (inverse s k y) = y

variable (r : Rule α β) (seed : α → β)

def forward : Nat → α → β
  | 0,s => r.base s
  | k+1,s => r.combine s (k+1) (forward k (r.advance s (k+1)))

def backward (s : α) : Nat → β
  | 0 => seed s
  | k+1 => r.inverse s k (backward s k)

def solution (s : α) : Int → β
  | .ofNat k => forward r k s
  | .negSucc k => backward r seed s k

def Solves (f : α → Int → β) : Prop :=
  (∀ s, f s 0 = r.base s) ∧
  ∀ s i, i ≠ 0 → f s i = r.combine s i (f (r.advance s i) (i-1))

theorem admissible (ok : ∀ s, r.allowed (seed s)) (s : α) (k : Nat) :
    r.allowed (backward r seed s k) := by
  induction k with
  | zero => exact ok s
  | succ k ih => exact r.closed _ _ _ ih

theorem solves (ok : ∀ s, r.allowed (seed s)) : Solves r (solution r seed) := by
  refine ⟨fun _ => rfl,?_⟩
  intro s i nz
  cases i with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ k =>
      rw [show Int.ofNat (k+1) - 1 = Int.ofNat k by change ((k+1 : Nat) : Int) - 1 = k; omega]
      rfl
  | negSucc k =>
    rw [r.fixed]
    exact (r.right s k _ (admissible r seed ok s k)).symm

theorem seedValue (s : α) : solution r seed s (-1) = seed s := rfl

variable {r} {f g : α → Int → β}

theorem forced (ok : Solves r f) (s : α) (k : Nat) : f s k = forward r k s := by
  induction k generalizing s with
  | zero => exact ok.1 s
  | succ k ih =>
    rw [ok.2 s _ (by omega),show ((k+1 : Nat) : Int) - 1 = k by omega,ih]
    rfl

theorem agree (left : Solves r f) (right : Solves r g) (s : α) (i : Int) (lo : 0 ≤ i) :
    f s i = g s i := by
  rw [← Int.toNat_of_nonneg lo,forced left,forced right]

#print axioms solves
#print axioms seedValue
#print axioms agree
end Makoto.S1.Raw.Full.Goal.Ranked.Chain
