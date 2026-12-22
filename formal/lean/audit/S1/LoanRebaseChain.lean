import CoreVCNativeSHA

/-! A block boundary can be used repeatedly for long Core files.
All incoming and outgoing states are checked by the kernel. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open Makoto.S1.CoreVC.Native.SHA256
set_option autoImplicit false
set_option maxRecDepth 4096

private theorem oneBlock (s : State) (xs ys : Octets) (len : xs.length = 64) :
    chain s (xs ++ ys) = chain (chain s xs) ys := by
  let f : Fin 64 → UInt8 := fun i => xs[i.val]'(by omega)
  have same : List.ofFn f = xs := by
    apply List.ext_getElem
    · simp [len]
    · intro i left right
      rw [List.getElem_ofFn]
  rw [← same]
  unfold chain
  rw [List.length_append,List.length_ofFn,show (64 + ys.length) / 64 = ys.length / 64 + 1 by omega]
  rfl

theorem joined (s : State) (xs ys : Octets) {n : Nat} (len : xs.length = 64*n) :
    chain s (xs ++ ys) = chain (chain s xs) ys := by
  induction n generalizing xs s with
  | zero =>
    simp at len
    subst xs
    rfl
  | succ n ih =>
    have left : (xs.take 64).length = 64 := by rw [List.length_take]; omega
    have right : (xs.drop 64).length = 64*n := by rw [List.length_drop]; omega
    have both := oneBlock s (xs.take 64) (xs.drop 64 ++ ys) left
    rw [← List.append_assoc,List.take_append_drop,ih _ _ right] at both
    have front := oneBlock s (xs.take 64) (xs.drop 64) left
    rw [List.take_append_drop] at front
    rw [front,both]

theorem through {s t u : State} {xs : Octets} {n : Nat} (len : 64*n ≤ xs.length)
    (left : chain s (xs.take (64*n)) = t) (right : chain t (xs.drop (64*n)) = u) :
    chain s xs = u := by
  have done := joined s (xs.take (64*n)) (xs.drop (64*n)) (n := n)
    (by rw [List.length_take,Nat.min_eq_left len])
  rw [List.take_append_drop,left,right] at done
  exact done

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
