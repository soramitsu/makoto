import Init

/-! Conditional forward flow. We reason pointwise at an arbitrary
valuation, so no assumption of independent run-time branch values is
needed. The certificate recurrence concerns incoming edges only. -/
namespace NiuePay.InnerFlow
set_option autoImplicit false

abbrev Truth := Nat → Bool

structure Graph where
  limit : Nat
  edge : Truth → Nat → Nat → Bool
  forward : ∀ x i j, edge x i j = true → i < j ∧ j ≤ limit

inductive Visit (g : Graph) (x : Truth) : Nat → Prop where
  | start : Visit g x 0
  | step {i j} : Visit g x i → g.edge x i j = true → Visit g x j

structure Certificate (g : Graph) where
  seen : Truth → Nat → Bool
  initial : ∀ x, seen x 0 = true
  incoming : ∀ x j, j ≠ 0 → (seen x j = true ↔ ∃ i, seen x i = true ∧ g.edge x i j = true)

theorem exact_path {g : Graph} (p : Certificate g) (x : Truth) (j : Nat) :
    p.seen x j = true ↔ Visit g x j := by
  constructor
  · induction j using Nat.strongRecOn with
    | ind j ih =>
      intro ok
      by_cases h : j = 0
      · subst j; exact .start
      obtain ⟨i,prev,edge⟩ := (p.incoming x j h).mp ok
      exact .step (ih i (g.forward x i j edge).1 prev) edge
  · intro walk
    induction walk with
    | start => exact p.initial x
    | step _ edge ih =>
      have earlier := (g.forward _ _ _ edge).1
      exact (p.incoming _ _ (by omega)).mpr ⟨_,ih,edge⟩

theorem blocked {g : Graph} (p : Certificate g) (j : Nat) (dead : ∀ x, p.seen x j = false)
    (x : Truth) : ¬Visit g x j := by
  rw [← exact_path p,dead]
  decide

theorem effect {g : Graph} (p : Certificate g) (j : Nat) (live guard : Truth → Bool)
    (ok : ∀ x, p.seen x j = (live x && guard x)) (x : Truth) :
    Visit g x j ↔ live x = true ∧ guard x = true := by
  rw [← exact_path p,ok,Bool.and_eq_true]

theorem exits {g : Graph} (p : Certificate g) (normal abrupt : Nat) (pending : Truth → Bool)
    (good : ∀ x, p.seen x normal = !pending x)
    (bad : ∀ x, p.seen x abrupt = pending x) (x : Truth) :
    (Visit g x normal ↔ pending x = false) ∧ (Visit g x abrupt ↔ pending x = true) := by
  simp [← exact_path p,good,bad]

/-- Reduction rules for the ordered Boolean diagrams. The reader
constructs each node at the least remaining test ordinal. -/
def fork (i : Nat) (lo hi : Truth → Bool) (x : Truth) := if x i then hi x else lo x

theorem collapse (i : Nat) (a : Truth → Bool) : fork i a a = a := by
  funext x; simp [fork]

theorem complement (i : Nat) (a b : Truth → Bool) :
    (fun x => !fork i a b x) = fork i (fun x => !a x) (fun x => !b x) := by
  funext x; cases h : x i <;> simp [fork,h]

theorem meet (i : Nat) (a b c d : Truth → Bool) :
    (fun x => fork i a b x && fork i c d x) =
    fork i (fun x => a x && c x) (fun x => b x && d x) := by
  funext x; cases h : x i <;> simp [fork,h]

#print axioms exact_path
#print axioms blocked
#print axioms effect
#print axioms exits
#print axioms collapse
#print axioms complement
#print axioms meet
end NiuePay.InnerFlow
