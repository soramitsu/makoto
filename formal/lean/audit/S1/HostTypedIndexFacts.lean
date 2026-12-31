import HostTypedSpecVerified

/-! Integer constraints used in proving that an expression reads an
    actual element. Keep all comparisons over unbounded integers. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


structure Quantities where
  argument : Nat → Int
  size : Nat → Int
  result : Int
  sizeOut : Int
  slot : Nat → Int

inductive Expr where
  | lit (n : Int)
  | arg (i : Nat)
  | len (i : Nat)
  | ret
  | extent
  | var (i : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  deriving DecidableEq

def val (q : Quantities) : Expr → Int
  | .lit n => n
  | .arg i => q.argument i
  | .len i => q.size i
  | .ret => q.result
  | .extent => q.sizeOut
  | .var i => q.slot i
  | .add x y => val q x + val q y
  | .sub x y => val q x - val q y

inductive Fact where
  | le (x y : Expr)
  | lt (x y : Expr)
  | eq (x y : Expr)
  | limit (x y z : Expr)
  deriving DecidableEq

def Holds (q : Quantities) : Fact → Prop
  | .le x y => val q x ≤ val q y
  | .lt x y => val q x < val q y
  | .eq x y => val q x = val q y
  | .limit x y z => val q x = val q y ∨ val q x ≤ val q z

def Valid (q : Quantities) (g : List Fact) := ∀ f ∈ g, Holds q f

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}

theorem combine (a : Valid q g) (b : Valid q h) : Valid q (g ++ h) := by
  intro f mem
  exact (List.mem_append.mp mem).elim (a f) (b f)

theorem single {f : Fact} (ok : Holds q f) : Valid q [f] := by
  intro x mem
  cases List.mem_singleton.mp mem
  exact ok

theorem vacuous : Valid q [] := by intro _ mem; contradiction

theorem less (a : Valid q g) (test : decide (Fact.lt s t ∈ g) = true) : val q s < val q t :=
  a _ (of_decide_eq_true test)

theorem leq (a : Valid q g) (test : decide (Fact.le s t ∈ g) = true) : val q s ≤ val q t :=
  a _ (of_decide_eq_true test)

theorem equal (a : Valid q g) (test : decide (Fact.eq s t ∈ g) = true) : val q s = val q t :=
  a _ (of_decide_eq_true test)

def atLeastZero (g : List Fact) (x : Expr) : Bool :=
  decide (.le (.lit 0) x ∈ g) ||
  (decide (.le (.lit 0) (.arg 1) ∈ g) &&
    (decide (.le (.arg 1) x ∈ g) || decide (.le (.add (.arg 1) (.lit 1)) x ∈ g))) ||
  (match x with
   | .lit k => decide (0 ≤ k)
   | .add i (.arg 1) => decide (.le (.lit 0) i ∈ g) && decide (.le (.lit 0) (.arg 1) ∈ g)
   | .sub .ret (.lit 1) => decide (.lt (.lit 0) .ret ∈ g)
   | _ => false)

theorem positive (a : Valid q g) (test : atLeastZero g s = true) : 0 ≤ val q s := by
  simp only [atLeastZero,Bool.or_eq_true,Bool.and_eq_true] at test
  rcases test with (direct | ⟨low,hi|hi⟩) | other
  · exact leq a direct
  · exact Int.le_trans (leq a low) (leq a hi)
  · have := leq a low
    have := leq a hi
    simp only [val] at *
    omega
  split at other <;> try contradiction
  · exact of_decide_eq_true other
  · have pair := Bool.and_eq_true_iff.mp other
    exact Int.add_nonneg (leq a pair.1) (leq a pair.2)
  have := less a other
  simp only [val] at *
  omega

#print axioms combine
#print axioms positive
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
