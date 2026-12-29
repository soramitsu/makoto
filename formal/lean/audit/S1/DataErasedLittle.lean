import DataErasedForallVerify

/-! The frame and concatenation laws used while assembling two consecutive
    four-byte writes. The arithmetic is on integers and has no word overflow
    hypothesis. The bounds describe half-open intervals in the source. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev Bytes := List Image
abbrev cell (s : Bytes) (i : Int) := nth (.int 0) s i

def value (s : Bytes) (a b t : Int) : Int :=
  if b ≤ a then t
  else if a < 0 ∨ s.length < b then t
  else (cell s a).num + 256 * value s (a+1) b t
termination_by (b-a).toNat
decreasing_by omega

def Wrote (s r : Bytes) (a b : Int) : Prop :=
  r.length = s.length ∧ ∀ i : Int, 0 ≤ i → i < r.length →
    (i < a ∨ b ≤ i) → cell r i = cell s i

variable {s r q : Bytes} {a b c : Int}

theorem first (pos : 0 ≤ a) (next : a < b) (end' : b ≤ s.length) (t : Int) :
    value s a b t = (cell s a).num + 256 * value s (a+1) b t := by
  rw [value,if_neg (by omega),if_neg (by omega)]

theorem empty (done : b ≤ a) (t : Int) : value s a b t = t := by
  rw [value,if_pos done]

theorem frame {a : Int} (start : 0 ≤ a) (left : b ≤ s.length) (right : b ≤ r.length)
    (eq : ∀ i, a ≤ i → i < b → cell s i = cell r i) (t : Int) :
    value s a b t = value r a b t := by
  by_cases done : b ≤ a
  · rw [empty done,empty done]
  rw [first start (by omega) left,first start (by omega) right,eq a (Int.le_refl _) (by omega)]
  rw [frame (a := a+1) (by omega) left right (fun i low high => eq i (by omega) high) t]
termination_by (b-a).toNat
decreasing_by omega

theorem together {a : Int} (start : 0 ≤ a) (low : a ≤ b) (high : b ≤ c) (end' : c ≤ s.length) (t : Int) :
    value s a c t = value s a b (value s b c t) := by
  by_cases done : b ≤ a
  · rw [empty done]
    rw [show a = b by omega]
  rw [first start (by omega) end',first start (by omega) (show b ≤ s.length by omega)]
  rw [together (a := a+1) (by omega) (by omega) high end' t]
termination_by (b-a).toNat
decreasing_by omega

theorem four (start : 0 ≤ a) (end' : a+4 ≤ s.length) (t : Int) :
    value s a (a+4) t = value s a (a+4) 0 + 4294967296*t := by
  have expand (u : Int) : value s a (a+4) u = (cell s a).num + 256 * ((cell s (a+1)).num +
      256 * ((cell s (a+2)).num + 256 * ((cell s (a+3)).num + 256 * u))) := by
    rw [first start (by omega) end',first (by omega) (by omega) end',
      show a+1+1 = a+2 by omega,first (by omega) (by omega) end',
      show a+2+1 = a+3 by omega,first (by omega) (by omega) end',empty (by omega)]
  rw [expand t,expand 0]
  omega

theorem eight (start : 0 ≤ a) (end' : a+8 ≤ s.length) :
    value s a (a+8) 0 = value s a (a+4) 0 + 4294967296*value s (a+4) (a+8) 0 := by
  rw [together start (b := a+4) (by omega) (by omega) end',four start (by omega)]

theorem adjacent (low : a ≤ b) (high : b ≤ c) (first : Wrote s r a b)
    (last : Wrote r q b c) : Wrote s q a c := by
  refine ⟨last.1.trans first.1,fun i pos inside outside => ?_⟩
  rw [last.2 i pos inside (by omega)]
  exact first.2 i pos (last.1 ▸ inside) (by omega)

#print axioms frame
#print axioms eight
#print axioms adjacent
end Makoto.S1.Raw.Full.Goal.Erased.Little
