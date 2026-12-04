import Std

namespace Norito.Native.PrivateWrites

-- Offsets are relative to the caller's SP. A record contains the current SP,
-- the effective byte offset and the width of an actual or summarized store.
abbrev Store := Int × Int × Nat

def valid (bound : Int) (w : Store) : Bool := decide
  (bound ≤ w.1 ∧ w.1 ≤ w.2.1 ∧ w.2.1 + w.2.2 ≤ 0)

def put (anything mem : Int → α) (w : Store) : Int → α := fun i =>
  if w.2.1 ≤ i ∧ i < w.2.1 + w.2.2 then anything i else mem i

theorem confined (ws : List Store) (bound i : Int) (ok : ws.all (valid bound) = true)
    (outside : i < bound ∨ 0 ≤ i) (anything mem : Int → α) :
    (ws.foldl (put anything) mem) i = mem i := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.foldl_cons]
    rw [ih ok.2]
    have h := of_decide_eq_true ok.1
    simp only [put]
    split <;> first | rfl | omega

end Norito.Native.PrivateWrites
