import CaptureLoop

/-!
The capacity sequence follows the measured growth policy. It is
independent of the receipts and of whether growth moves the allocation.
The bounds in Packed alone do not determine an exact capacity.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def power (n : Nat) : Prop := n = 0 ∨ ∃ k : Nat, n = 2^k

private theorem grown (w : Bool) (v : Buffer) (old : power v.cap) :
    power (reserve w v).cap := by
  rw [reserve]
  split
  · change power (max (minimum w) (2*v.cap))
    by_cases small : 2*v.cap ≤ minimum w
    · rw [Nat.max_eq_left small]
      cases w
      · exact .inr ⟨3,rfl⟩
      · exact .inr ⟨2,rfl⟩
    · rw [Nat.max_eq_right (by omega)]
      rcases old with eq | ⟨k,eq⟩
      · exact .inl (by rw [eq, Nat.mul_zero])
      · exact .inr ⟨k+1, by rw [eq, Nat.pow_succ, Nat.mul_comm]⟩
  · exact old

variable {m : Memory} {p : Word} {vs : Vectors}

private theorem preserved {fuel : Nat} {left : Word} {initial : Vectors}
    (run : drive stores m fuel p left initial = some vs)
    (c : Nat) (hc : c < 8) (old : power (initial c).cap) : power (vs c).cap := by
  induction fuel generalizing p left initial with
  | zero =>
    rw [drive] at run
    split at run
    · cases Option.some.inj run
      exact old
    · contradiction
  | succ fuel ih =>
    rw [drive] at run
    split at run
    · contradiction
    · obtain ⟨r, _, next⟩ := Option.bind_eq_some_iff.mp run
      apply ih next
      rw [each _ r c hc]
      exact grown _ _ old

theorem capacity {count : Word} (run : construct stores m p count = some vs)
    (c : Nat) (hc : c < 8) :
    (vs c).cap = 0 ∨ ∃ k : Nat, (vs c).cap = 2^k := by
  unfold construct at run
  exact preserved run c hc (.inl rfl)

theorem millionCap {rows : List Row} (run : construct stores m p 1000000 = some vs)
    (ok : Represents vs rows) (size : rows.length = 1000000)
    (c : Nat) (hc : c < 8) : (vs c).cap = 1048576 := by
  have len := (ok c hc).size.trans size
  have enough := (ok c hc).reserved
  have bound := (ok c hc).ceiling
  obtain ⟨k,eq⟩ := (capacity run c hc).resolve_left (by omega)
  have lower : 19 < k := by
    apply Nat.lt_of_not_ge
    intro h
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have upper : k < 21 := by
    apply Nat.lt_of_not_ge
    intro h
    have large := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  rw [eq, show k = 20 by omega]

#print axioms capacity
#print axioms millionCap
end NiuePay.A64.Deferred.Capture
