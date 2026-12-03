import Makoto.Proof.Termination

namespace MakotoTerminationTests

-- A nested tail with leading components equal by arithmetic.
theorem decrease_third (a b k : Int) (h : (0 : Int) < k) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)
      (((a + (0 : Int)) + (1 : Int)).toNat, ((b - (0 : Int)) + (1 : Int)).toNat,
        ((k - (1 : Int)) + (1 : Int)).toNat)
      ((a + (1 : Int)).toNat, (b + (1 : Int)).toNat, (k + (1 : Int)).toNat) := by
  makoto_decreasing

theorem update_shrinking_prefix (s : List Int) (i v : Int) (h : (0 : Int) < Makoto.Seq.len s) :
    (Makoto.Seq.len (Makoto.Seq.update
      (Makoto.Seq.subrange s (0 : Int) (Makoto.Seq.len s - (1 : Int))) i v) + (1 : Int)).toNat <
    (Makoto.Seq.len s + (1 : Int)).toNat := by
  makoto_decreasing

theorem push_concat (s t : List Int) (v : Int) :
    (Makoto.Seq.len s + (1 : Int)).toNat <
    (Makoto.Seq.len (Makoto.Seq.concat (Makoto.Seq.push s v) t) + (1 : Int)).toNat := by
  makoto_decreasing

theorem branch_rank (n : Int) (h : (0 : Int) < n) :
    ((if c1 : n = (0 : Int) then n else n - (1 : Int)) + (1 : Int)).toNat <
    ((if c2 : (0 : Int) < n then n else (0 : Int)) + (1 : Int)).toNat := by
  makoto_decreasing

theorem from_zero_to_minus_one :
    ((-1 : Int) + (1 : Int)).toNat < ((0 : Int) + (1 : Int)).toNat := by
  makoto_decreasing

theorem equal_negative_prefix (k : Int) (h : (0 : Int) ≤ k) :
    Prod.Lex Nat.lt Nat.lt
      (((-2 : Int) + (1 : Int)).toNat, ((k - (1 : Int)) + (1 : Int)).toNat)
      (((-2 : Int) + (1 : Int)).toNat, (k + (1 : Int)).toNat) := by
  makoto_decreasing

-- Rejected raw edges. The first theorem mirrors TerminationRejected.lean.in:
-- even handing the tactic a proof of the encoded goal cannot discharge its raw premise.
theorem reject_increasing_prefix (x y : Int) (h : x ≤ (-2 : Int) ∧ (0 : Int) < y) :
    Prod.Lex Nat.lt Nat.lt
      (((x + (1 : Int)) + (1 : Int)).toNat, ((y - (1 : Int)) + (1 : Int)).toNat)
      ((x + (1 : Int)).toNat, (y + (1 : Int)).toNat) := by
  have encoded : Prod.Lex Nat.lt Nat.lt
      (((x + (1 : Int)) + (1 : Int)).toNat, ((y - (1 : Int)) + (1 : Int)).toNat)
      ((x + (1 : Int)).toNat, (y + (1 : Int)).toNat) := by
    have equalRank : ((x + (1 : Int)) + (1 : Int)).toNat = (x + (1 : Int)).toNat := by omega
    rw [equalRank]
    apply Prod.Lex.right
    simp only [Nat.lt_eq]
    omega
  fail_if_success makoto_decreasing
  exact encoded

-- Strict descent at a negative old component also fails. Both closed ranks compute to zero.
theorem reject_closed_prefix (k : Int) (h : (0 : Int) < k) :
    Prod.Lex Nat.lt Nat.lt
      (((-3 : Int) + (1 : Int)).toNat, ((k - (1 : Int)) + (1 : Int)).toNat)
      (((-2 : Int) + (1 : Int)).toNat, (k + (1 : Int)).toNat) := by
  fail_if_success makoto_decreasing
  apply Prod.Lex.right
  simp only [Nat.lt_eq]
  omega

theorem no_equal_rank (n : Int) : ¬ ((n + (1 : Int)).toNat < (n + (1 : Int)).toNat) := by
  fail_if_success have : (n + (1 : Int)).toNat < (n + (1 : Int)).toNat := by makoto_decreasing
  omega

end MakotoTerminationTests
