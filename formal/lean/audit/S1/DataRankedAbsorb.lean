import DataRankedFinitePackage

/-! A terminating positive countdown can still have an unbounded
    negative tail. If every combination preserves one common answer,
    that answer gives a solution below zero, even as the other
    arguments change. No uniqueness is assumed for negative inputs. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Absorb
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Rule where
  index : Args → Image
  next : Args → Args
  initial : Args → Image
  combine : Args → Image → Image
  fixed : Image
  predecessor : ∀ xs, index (next xs) = .int ((index xs).num-1)
  preserves : ∀ xs, combine xs fixed = fixed

variable (r : Rule)
open Classical in
noncomputable def body (x : Args → Image) (xs : Args) : Image :=
  if r.index xs = .int 0 then r.initial xs else r.combine xs (x (r.next xs))

open Classical in
noncomputable def result (xs : Args) : Image :=
  if r.index xs = .int 0 then r.initial xs
  else if _pos : 0 < (r.index xs).num then r.combine xs (result (r.next xs))
  else r.fixed
termination_by (r.index xs).num.toNat
decreasing_by rw [r.predecessor,Image.numInt]; omega

theorem below (xs : Args) (neg : (r.index xs).num < 0) : result r xs = r.fixed := by
  have nonzero : r.index xs ≠ .int 0 := by
    intro z
    simp [z] at neg
  rw [result,if_neg nonzero,dif_neg (by omega)]

theorem solves (xs : Args) : result r xs = body r (result r) xs := by
  rw [body,result]
  split
  · rfl
  split
  · rfl
  rw [below r (r.next xs) (by rw [r.predecessor,Image.numInt]; omega),r.preserves]

theorem forced {x : Args → Image} (ok : ∀ xs, x xs = body r x xs) (xs : Args) (n : Nat)
    (eq : r.index xs = .int n) : x xs = result r xs := by
  induction n generalizing xs with
  | zero =>
    change r.index xs = .int 0 at eq
    rw [ok xs,body,result,if_pos eq,if_pos eq]
  | succ n ih =>
    have nonzero : r.index xs ≠ .int 0 := by
      intro z
      have h := congrArg Image.num (eq.symm.trans z)
      simp at h
      omega
    have next : r.index (r.next xs) = .int n := by
      rw [r.predecessor,eq,Image.numInt]
      congr 1
      omega
    rw [ok xs,body,result,if_neg nonzero,if_neg nonzero,
      dif_pos (by rw [eq,Image.numInt]; omega),ih _ next]

#print axioms below
#print axioms solves
#print axioms forced
end Makoto.S1.Raw.Full.Goal.Ranked.Absorb
