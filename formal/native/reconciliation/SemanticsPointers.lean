import SemanticsFlow

/- Outer GMP object addresses, distinct from the buffers internal to GMP.
   A forwarded lbits result may change its length and magnitude. Only
   allocation binds its payload pointer. Destruction removes that binding. -/
namespace NiuePay.SemanticsPointers
open SemanticsFlow
set_option autoImplicit false

abbrev Table := Nat → Option Nat

def Unique (h : Table) : Prop :=
  ∀ i j a, h i = some a → h j = some a → i = j

def put (h : Table) (i : Nat) (v : Option Nat) : Table :=
  fun k => if k = i then v else h k

inductive Lifetime : Table → Table → Prop where
  | alloc {h : Table} {i a : Nat} :
      h i = none → (∀ j, h j ≠ some a) → Lifetime h (put h i (some a))
  | release {h : Table} {i a : Nat} :
      h i = some a → Lifetime h (put h i none)
  | use (h : Table) : Lifetime h h

inductive History : Table → Prop where
  | empty : History (fun _ => none)
  | next {h k : Table} : History h → Lifetime h k → History k

variable {h k : Table} {i j a b : Nat}

theorem preserve (start : Unique h) (step : Lifetime h k) : Unique k := by
  cases step with
  | use => exact start
  | release old =>
    intro x y p hx hy
    simp only [put] at hx hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    exact start _ _ _ hx hy
  | @alloc dst addr _ fresh =>
    intro x y p hx hy
    by_cases first : x = dst
    · subst x
      simp [put] at hx
      subst p
      by_cases last : y = dst
      · exact last.symm
      · exact (fresh y (by simpa [put,last] using hy)).elim
    · by_cases last : y = dst
      · subst y
        simp [put] at hy
        subst p
        exact (fresh x (by simpa [put,first] using hx)).elim
      · exact start x y p (by simpa [put,first] using hx) (by simpa [put,last] using hy)

theorem injective (trace : History h) : Unique h := by
  induction trace with
  | empty => simp [Unique]
  | next _ op ih => exact preserve ih op

theorem separated (trace : History h) (x : h i = some a) (y : h j = some b)
    (different : i ≠ j) : a ≠ b := by
  rintro rfl
  exact different (injective trace _ _ _ x y)

/-- An argument may belong to any active ancestor, including through a
    sequence of output-pointer forwards. Local indices name global cells. -/
theorem caller (owner : Nat → Proc) (trace : History h) (x : h i = some a)
    (y : h j = some b) (uses : (owner i).cells ≠ 0)
    (stack : Nested (owner i) (owner j)) : a ≠ b := by
  refine separated trace x y ?_
  rintro rfl
  exact noReentry uses stack rfl

theorem retained (start : h i = some a) (prior : History h) (x : i ≠ j)
    (step : Lifetime h k)
    (changes : ∀ l, h l ≠ k l → l = j) :
    k i = some a ∧ Unique k := by
  have same : h i = k i := by
    apply Classical.byContradiction
    intro e
    exact x (changes i e)
  exact ⟨same.symm.trans start,preserve (injective prior) step⟩

#print axioms preserve
#print axioms injective
#print axioms separated
#print axioms caller
#print axioms retained
end NiuePay.SemanticsPointers
