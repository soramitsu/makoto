import Dispatch

/-! Classify every post-match exception, independently of dynamic coverage.
At a matching row each exception bit is fixed by one of the initial tests.
This does not assume that any previous alternative failed. -/
namespace NiuePay.Dispatch
open SailFields (slice)
set_option autoImplicit false

def covers (i : Nat) (t : Test) : Bool :=
  decide ((t.1 = 0 ∧ t.2.1 = 0) ∨ (t.1 ≤ i ∧ i-t.1 < t.2.1))

def disagrees (p : Nat × Nat) (t : Test) :=
  t.2.2.testBit (p.1-t.1) != decide (p.2 = 1)

theorem forcedBit (w i : Nat) (t : Test) (hit : hits false w t = true)
    (cov : covers i t = true) :
    t.2.2.testBit (i-t.1) = w.testBit i := by
  obtain ⟨lo,k,v⟩ := t
  have eq : field false w (lo,k) = v := beq_iff_eq.mp hit
  subst v
  simp only [covers,decide_eq_true_eq] at cov
  rcases cov with ⟨rfl,rfl⟩ | ⟨loi,ik⟩
  · rfl
  · have ne : (lo,k) ≠ (0,0) := by simp; omega
    simp only [field,ne,if_false,Bool.false_eq_true,slice,← Nat.shiftRight_eq_div_pow,
      Nat.testBit_mod_two_pow,ik,decide_true,Bool.true_and,Nat.testBit_shiftRight,
      Nat.add_sub_of_le loi]

theorem test_fixed (w : Nat) (p : Nat × Nat) (t : Test)
    (limit : p.2 < 2) (hit : hits false w t = true) (cov : covers p.1 t = true) :
    disagrees p t = bad false w p := by
  unfold disagrees
  rw [forcedBit w _ _ hit cov]
  have bit : w.testBit p.1 = decide (slice w (p.1,1) = 1) := by
    have h := Nat.testBit_shiftRight (i := p.1) (j := 0) w
    rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.add_zero] at h
    exact h.symm
  rw [bit]
  generalize hx : slice w (p.1,1) = x
  have small : x < 2 := by rw [← hx]; exact Nat.mod_lt _ (by decide : 0 < 2^1)
  simp only [bad,Bool.false_eq_true,if_false,hx]
  generalize p.2 = v at *
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl <;> decide

def known (r : Row) (p : Nat × Nat) :=
  decide (p.2 < 2) && r.need.any (covers p.1)

def contradicts (r : Row) (p : Nat × Nat) :=
  r.need.any (fun t => covers p.1 t && disagrees p t)

def classified (forced : List Nat) (r : Row) :=
  r.invalid.all (known r) && (r.invalid.any (contradicts r) == forced.contains r.tag)

theorem classification {forced : List Nat} {r : Row} (h : classified forced r = true)
    (w : Nat) (see : Int) (hit : eligible false w see r = true) :
    r.invalid.any (bad false w) = forced.contains r.tag := by
  simp only [eligible,Bool.and_eq_true_iff] at hit
  simp only [classified,Bool.and_eq_true_iff,beq_iff_eq] at h
  rw [← h.2]
  have same (p : Nat × Nat) (inRow : p ∈ r.invalid) : bad false w p = contradicts r p := by
    have ok := List.all_eq_true.mp h.1 p inRow
    simp only [known,Bool.and_eq_true_iff,decide_eq_true_eq,List.any_eq_true] at ok
    have each (t : Test) (ht : t ∈ r.need) (cov : covers p.1 t = true) :
        disagrees p t = bad false w p :=
      test_fixed w p t ok.1 (List.all_eq_true.mp hit.1.1.1 t ht) cov
    apply Bool.eq_iff_iff.mpr
    simp only [contradicts,List.any_eq_true,Bool.and_eq_true_iff]
    constructor
    · intro badBit
      obtain ⟨t,ht,ct⟩ := ok.2
      exact ⟨t,ht,ct,(each t ht ct).trans badBit⟩
    · rintro ⟨t,ht,ct,dt⟩
      exact (each t ht ct).symm.trans dt
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,hb⟩
    exact ⟨p,hp,(same p hp).symm.trans hb⟩
  · rintro ⟨p,hp,hb⟩
    exact ⟨p,hp,(same p hp).trans hb⟩

#print axioms classification
end NiuePay.Dispatch
