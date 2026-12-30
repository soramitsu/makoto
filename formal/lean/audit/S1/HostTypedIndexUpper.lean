import HostTypedIndexFacts

/-! Derived inequalities for reads under a length equality, a bounded
    loop, a shift, or the distinguished end-of-frame result. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}

def fitsLength (g : List Fact) (k : Int) (t : Expr) :=
  [0,1,2,3,4,5,6,7].any fun j : Int =>
    decide (k < j ∧ Fact.eq t (.lit j) ∈ g) ||
      (decide (k ≤ j ∧ Fact.eq (.arg 1) (.lit j) ∈ g) && decide (Fact.lt (.arg 1) t ∈ g))

theorem constant (ok : Valid q g) (test : fitsLength g k t = true) : k < val q t := by
  obtain ⟨j,_,hit⟩ := List.any_eq_true.mp test
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with ⟨lt,eq⟩|⟨⟨le,eq⟩,lt⟩
  · have h : val q t = j := ok _ eq
    omega
  have h : q.argument 1 = j := ok _ eq
  have z : q.argument 1 < val q t := ok _ lt
  omega

def sentinel : Int := 18446744073709551615

def below (g : List Fact) (s t : Expr) : Bool :=
  decide (Fact.lt s t ∈ g) ||
  (decide (Fact.le (.arg 2) t ∈ g) &&
    (decide (Fact.lt s (.arg 2) ∈ g) ||
      (decide (Fact.lt s (.sub (.arg 2) (.arg 1)) ∈ g) &&
       decide (Fact.le (.lit 0) (.arg 1) ∈ g)))) ||
  (match s with
   | .lit k => fitsLength g k t ||
       (decide (k = 0) && decide (Fact.le (.lit 0) (.arg 1) ∈ g) && decide (Fact.lt (.arg 1) t ∈ g))
   | .add i (.arg 1) => decide (Fact.lt i (.sub (.arg 2) (.arg 1)) ∈ g) &&
       decide (Fact.le (.arg 2) t ∈ g)
   | .sub .ret (.lit 1) => decide (Fact.limit .ret (.lit sentinel) t ∈ g) &&
       decide (Fact.lt .ret (.lit sentinel) ∈ g)
   | _ => false)

theorem upper (a : Valid q g) (test : below g s t = true) : val q s < val q t := by
  simp only [below,Bool.or_eq_true,Bool.and_eq_true] at test
  rcases test with (direct | ⟨high,lo|⟨lo,pos⟩⟩) | other
  · exact less a direct
  · exact Int.lt_of_lt_of_le (less a lo) (leq a high)
  · have := less a lo
    have := leq a high
    have := leq a pos
    simp only [val] at *
    omega
  split at other <;> try contradiction
  · simp only [Bool.or_eq_true,Bool.and_eq_true] at other
    rcases other with yes|⟨⟨zero,base⟩,last⟩
    · exact constant a yes
    cases of_decide_eq_true zero
    exact Int.lt_of_le_of_lt (leq a base) (less a last)
  · have pair := Bool.and_eq_true_iff.mp other
    have := less a pair.1
    have := leq a pair.2
    simp only [val] at *
    omega
  have pair := Bool.and_eq_true_iff.mp other
  have stop : q.result = sentinel ∨ q.result ≤ val q t := a _ (of_decide_eq_true pair.1)
  have before := less a pair.2
  simp only [val] at *
  omega

def within (g : List Fact) (s t : Expr) := atLeastZero g s && below g s t

theorem inside (ok : Valid q g) (test : within g s t = true) :
    0 ≤ val q s ∧ val q s < val q t := by
  have hit := Bool.and_eq_true_iff.mp test
  exact ⟨positive ok hit.1,upper ok hit.2⟩

#print axioms constant
#print axioms upper
#print axioms inside
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
