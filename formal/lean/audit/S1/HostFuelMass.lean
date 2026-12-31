import HostLockStepMeter
import HostRegistryFuelTransit

namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def score (q : Option (Raw.Config C)) := (q.map meter).getD 0

/-- Count work below an arbitrary task number. Taking every finite
    cutoff avoids needing a separate hypothesis about live task IDs. -/
def mass (f : Nat → Option (Raw.Config C)) : Nat → Nat
  | 0 => 0
  | j+1 => mass f j + score (f j)

def atSlot (i d j : Nat) := if i = j then d else 0

theorem massMono (f : Nat → Option (Raw.Config C)) : ∀ i j, i ≤ j → mass f i ≤ mass f j := by
  intro i j le
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [mass]; omega

theorem sumSlots (f g : Nat → Option (Raw.Config C)) (i j left right extra n : Nat)
    (le : ∀ k, score (g k) + atSlot i left k ≤
      score (f k) + atSlot i right k + atSlot j extra k) :
    mass g n + (if i < n then left else 0) ≤
      mass f n + (if i < n then right else 0) + (if j < n then extra else 0) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h := le n
    simp only [atSlot] at h
    rw [mass,mass]
    grind

theorem seedScore (cur : Raw.Cursor C) (p : Program) (fid : Nat) :
    score (Raw.beginAt cur p fid) ≤ 2 := by
  simp only [Raw.beginAt,Option.bind_eq_bind]
  cases p.fns[fid]? with
  | none => exact Nat.zero_le _
  | some f =>
    simp only [Option.bind_some]
    cases f.body with
    | none => exact Nat.zero_le _
    | some body => exact Nat.le_refl 2

theorem seedMass (cur : Raw.Cursor C) (p : Program) (fid : Nat) (seed : Seed) (n : Nat) :
    mass (initial cur p fid seed : System C V).stack n ≤ 2 := by
  have bound : ∀ j, mass (initial cur p fid seed : System C V).stack j =
      if 1 < j then score (Raw.beginAt cur p fid) else 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [mass,ih]
      simp only [initial]
      have zero : score (none : Option (Raw.Config C)) = 0 := rfl
      grind
  rw [bound]
  split
  · exact seedScore _ _ _
  · exact Nat.zero_le _

#print axioms massMono
#print axioms sumSlots
#print axioms seedScore
#print axioms seedMass
end Makoto.S1.Cooperative.Network.Registry.Fuel
