import audit.NativeProof.DescentBounds

namespace NativeProof.Descent

def ordered (low high : Nat) (facts : List IndexedFact) : Bool :=
  facts.any fun f =>
    (ordersForward f.relation &&
      f.left == low && f.right == high) ||
    (f.relation == orderReverse && f.left == high && f.right == low)

theorem ordered_sound (value : Nat → Int) (low high : Nat) (facts : List IndexedFact)
    (valid : ∀ f ∈ facts, f.valid value) (ok : ordered low high facts = true) :
    value low ≤ value high := by
  obtain ⟨⟨op, l, r⟩, mem, chosen⟩ := List.any_eq_true.mp ok
  have row := valid _ mem
  cases op <;> simp [ordersForward, orderReverse, Bool.or_eq_true, Bool.and_eq_true] at chosen <;>
    simp [IndexedFact.valid, holds] at row <;> grind

inductive Direction | add | sub
  deriving DecidableEq

def applyStep (op : Direction) (base delta : Int) :=
  match op with | .add => base + delta | .sub => base - delta

def distance (op : Direction) (old new : Int) :=
  match op with | .add => new - old | .sub => old - new

structure Step where
  op : Direction
  left : Nat
  delta : Nat

/-- One iteration for each node allowed by the Rust loop. Exhausting the
loop cannot admit a recursive edge, even if the next node is the old key. -/
def moved (node : Nat → Option Step) (atLeast : Nat → Int → Bool) (op : Direction) (old : Nat) :
    Nat → Nat → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, new, strict =>
    if new == old then strict else
    match node new with
    | none => false
    | some s =>
      s.op == op && atLeast s.delta 0 &&
      moved node atLeast op old fuel s.left (strict || atLeast s.delta 1)

theorem moved_sound (value : Nat → Int) (node : Nat → Option Step)
    (atLeast : Nat → Int → Bool) (op : Direction) (old : Nat)
    (nodes : ∀ k s, node k = some s → value k = applyStep s.op (value s.left) (value s.delta))
    (bounds : ∀ k n, atLeast k n = true → n ≤ value k)
    (fuel new : Nat) (strict : Bool)
    (ok : moved node atLeast op old fuel new strict = true) :
    0 ≤ distance op (value old) (value new) ∧
      (strict = false → 0 < distance op (value old) (value new)) := by
  induction fuel generalizing new strict with
  | zero => simp [moved] at ok
  | succ fuel ih =>
    by_cases eq : new = old
    · subst new
      simp [moved] at ok
      cases op <;> simp [distance, ok]
    · cases shape : node new with
      | none => simp [moved, eq, shape] at ok
      | some s =>
        simp [moved, eq, shape, Bool.and_eq_true] at ok
        obtain ⟨⟨same, nn⟩, tail⟩ := ok
        have delta := bounds s.delta 0 nn
        have eval := nodes new s shape
        rw [same] at eval
        obtain ⟨rest, restPos⟩ := ih _ _ tail
        have stepDist : distance op (value old) (value new) =
            distance op (value old) (value s.left) + value s.delta := by
          rw [eval]
          cases op <;> simp only [distance, applyStep] <;> omega
        rw [stepDist]
        constructor
        · omega
        · intro seed
          subst strict
          cases pos : atLeast s.delta 1
          · have := restPos (by simp [pos])
            omega
          · have := bounds s.delta 1 pos
            omega

theorem strict_move (value : Nat → Int) (node : Nat → Option Step)
    (bounds : Nat → Int → Bool) (op : Direction) (old new : Nat)
    (nodes : ∀ k s, node k = some s → value k = applyStep s.op (value s.left) (value s.delta))
    (valid : ∀ k n, bounds k n = true → n ≤ value k)
    (ok : moved node bounds op old moveLimit new false = true) :
    0 < distance op (value old) (value new) :=
  (moved_sound _ _ _ _ _ nodes valid _ _ _ ok).2 rfl

end NativeProof.Descent
