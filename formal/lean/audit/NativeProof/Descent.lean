import audit.NativeProof.DescentSource
import audit.NativeProof.Prelude

namespace NativeProof.Descent

def holds (op : Relation) (a b : Int) : Prop :=
  match op with
  | .le => a ≤ b | .lt => a < b | .ge => b ≤ a | .gt => b < a
  | .equal => a = b | .unequal => a ≠ b

def hasTruth (p : Prop) : Bool → Prop
  | true => p
  | false => ¬p

structure Fact where
  relation : Relation
  left : Int
  right : Int

def Fact.valid (f : Fact) := holds f.relation f.left f.right

def fact (op : Relation) (a b : Int) (truth : Bool) : Fact :=
  let (result, swap) := normalize op truth
  if swap then ⟨result, b, a⟩ else ⟨result, a, b⟩

theorem normalize_sound (op : Relation) (a b : Int) (truth : Bool)
    (h : hasTruth (holds op a b) truth) : (fact op a b truth).valid := by
  cases op <;> cases truth <;> simp [hasTruth, fact, Fact.valid, normalize, holds] at * <;> omega

/-- The relations that a guard can leave behind. -/
def kept (r : Relation) : Prop := ∃ op truth, (normalize op truth).1 = r

theorem kept_cases {r : Relation} (h : kept r) :
    r = .le ∨ r = .lt ∨ r = .equal ∨ r = .unequal := by
  obtain ⟨op, truth, rfl⟩ := h
  cases op <;> cases truth <;> simp [normalize]

inductive Guard
  | compare (op : Relation) (a b : Int)
  | neg (g : Guard)
  | both (left right : Guard)
  | other (value : Prop)

def Guard.meaning : Guard → Prop
  | .compare op a b => holds op a b
  | .neg g => ¬g.meaning
  | .both a b => a.meaning ∧ b.meaning
  | .other p => p

def assume : Guard → Bool → List Fact
  | .compare op a b, truth => [fact op a b truth]
  | .neg g, truth => assume g (!truth)
  | .both a b, true => assume a true ++ assume b true
  | .both _ _, false | .other _, _ => []

/-- On a successful visit, all facts appended from the active guard are valid.
Restricting the visits by a resource budget cannot add an assumption. -/
theorem assume_sound (g : Guard) (truth : Bool) (h : hasTruth g.meaning truth) :
    ∀ f ∈ assume g truth, f.valid := by
  induction g generalizing truth with
  | compare op a b =>
    intro f hf
    simp only [assume, List.mem_singleton] at hf
    exact hf ▸ normalize_sound op a b truth h
  | neg g ih =>
    apply ih
    cases truth <;> simp [hasTruth, Guard.meaning] at * <;> assumption
  | both a b ia ib =>
    cases truth with
    | false => simp [assume]
    | true =>
      intro f hf
      rcases List.mem_append.mp hf with ha | hb
      · exact ia true h.1 f ha
      · exact ib true h.2 f hb
  | other p => simp [assume]

theorem strict_bound (c maximum x : Int) (h : c < x) : min maximum (c + 1) ≤ x := by omega

theorem strengthen_bound (x prior bound : Int) (hp : prior ≤ x) (hb : bound ≤ x) :
    max prior bound ≤ x := by omega

theorem nonzero_bound (x : Int) (h : 0 ≤ x) (ne : x ≠ 0) : 1 ≤ x := by omega

/-- This is the chain consumed from the outermost arithmetic node toward the
original endpoint. The strict bit becomes set when at least one delta is positive. -/
theorem moved_positive (steps : List Int) (nonnegative : ∀ x ∈ steps, 0 ≤ x)
    (strict : ∃ x ∈ steps, 1 ≤ x) : 0 < steps.sum := by
  have nonneg (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have head := h x (by simp)
      have tail := ih (fun i hi => h i (by simp [hi]))
      simp only [List.sum_cons]
      omega
  induction steps with
  | nil => simp at strict
  | cons x xs ih =>
    have hx := nonnegative x (by simp)
    have rest : ∀ i ∈ xs, 0 ≤ i := fun i hi => nonnegative i (by simp [hi])
    obtain ⟨i, hi, pos⟩ := strict
    rw [List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hin
    · have := nonneg xs rest
      omega
    · have := ih rest ⟨i, hin, pos⟩
      omega

inductive Edge : Int → Int → Prop
  | scalar (m d : Int) (base : 0 ≤ m) (positive : 0 < d) : Edge m (m - d)
  | quotient (m d : Int) (base : 1 ≤ m) (divisor : 2 ≤ d) : Edge m (m / d)
  | high (a b : Int) (ds : List Int) (base : a ≤ b)
      (nonnegative : ∀ x ∈ ds, 0 ≤ x) (positive : ∃ x ∈ ds, 1 ≤ x) :
      Edge (b - a) ((b - ds.sum) - a)
  | low (a b : Int) (ds : List Int) (base : a ≤ b)
      (nonnegative : ∀ x ∈ ds, 0 ≤ x) (positive : ∃ x ∈ ds, 1 ≤ x) :
      Edge (b - a) (b - (a + ds.sum))
  | shorten (s : List Int) (ds : List Int) (base : 1 ≤ Makoto.Seq.len s)
      (nonnegative : ∀ x ∈ ds, 0 ≤ x) (positive : ∃ x ∈ ds, 1 ≤ x) :
      Edge (Makoto.Seq.len s) (Makoto.Seq.len (Makoto.Seq.subrange s 0 (Makoto.Seq.len s - ds.sum)))

theorem edge_decreases {old new : Int} (h : Edge old new) :
    (new + 1).toNat < (old + 1).toNat := by
  cases h with
  | scalar m d nonnegative pos => exact Makoto.Termination.embedLast ⟨nonnegative, by omega⟩
  | quotient m d pos divisor => exact Source.positive_quotient_descent _ _ (by omega) divisor
  | high a b ds base nonnegative positive =>
    have := moved_positive ds nonnegative positive
    exact Makoto.Termination.embedLast ⟨by omega, by omega⟩
  | low a b ds base nonnegative positive =>
    have := moved_positive ds nonnegative positive
    exact Makoto.Termination.embedLast ⟨by omega, by omega⟩
  | shorten s ds base nonnegative positive =>
    have := moved_positive ds nonnegative positive
    apply Makoto.Termination.embedLast
    simp only [Makoto.Seq.len, Makoto.Seq.subrange, Int.toNat_zero, List.drop_zero,
      Nat.sub_zero, List.length_take] at *
    omega

example : holds .lt 0 1 ∧ ¬holds .lt 1 0 := by simp [holds]
example : ¬((0 / (2 : Int) + 1).toNat < (0 + (1 : Int)).toNat) := by decide

end NativeProof.Descent
