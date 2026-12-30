import HostTypedHeightRun

/-! Exact rectangular resource condition. At insufficient budgets
    one of the two named limits is reached. No order of the failures
    is presumed when both limits are small. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}
variable [DecidableEq V] {fid : Nat} {seed : Seed} {xs : List (Answer V)}

def target (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :=
  runHeight cur p xs.length c (initial cur p fid seed) xs

def Clear (z : System C V) :=
  z.pool.stop ≠ .fault .steps ∧ z.pool.stop ≠ .fault .depth

def Room (r : Nat × System C V) (b : Raw.Budget) :=
  r.1 ≤ b.depth ∧ r.2.pool.spent ≤ b.steps

omit [DecidableEq V] in
private theorem starts (cur : Raw.Cursor C) (p : Schema.Program) (fid : Nat) (seed : Seed) :
    Clear (initial cur p fid seed : System C V) := by simp [Clear,initial]

theorem wide (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) (d : Nat) :
    let u := run cur p ⟨xs.length,d⟩ c (initial cur p fid seed) xs
    let r := target cur p c fid seed xs
    u.pool.stop ≠ .fault .steps ∧ (u = r.2 ↔ r.1 ≤ d) ∧
      (u.pool.stop = .fault .depth ↔ d < r.1) := by
  exact ⟨covered (starts _ _ _ _).1 (by simp [initial]),
    threshold cur p _ c _ xs (starts _ _ _ _).2 d⟩

theorem clear (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    Clear (target cur p c fid seed xs).2 := by
  let r := target cur p c fid seed xs
  obtain ⟨paid,same,low⟩ := wide cur p c fid seed xs r.1
  have ok := same.mpr (Nat.le_refl _)
  rw [ok] at paid low
  exact ⟨paid,fun shallow => Nat.lt_irrefl _ (low.mp shallow)⟩

theorem joint (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    let u := run cur p b c (initial cur p fid seed) xs
    let r := target cur p c fid seed xs
    (Clear u ↔ Room r b) ∧ (u = r.2 ↔ Room r b) := by
  let r := target cur p c fid seed xs
  let start : System C V := initial cur p fid seed
  let large : Raw.Budget := ⟨xs.length,b.depth⟩
  let ref := run cur p large c start xs
  let u := run cur p b c start xs
  obtain ⟨paid,same,short⟩ := wide cur p c fid seed xs b.depth
  have compare : if ref.pool.spent ≤ b.steps then u = ref else u.pool.stop = .fault .steps :=
    cutoff (s := start) (b := large) (other := b) paid rfl (Nat.zero_le _)
  have forward : Clear u → Room r b := by
    intro safe
    have fits : ref.pool.spent ≤ b.steps := by
      apply Classical.byContradiction
      intro low
      exact safe.1 ((if_neg low).mp compare)
    have hit : u = ref := (if_pos fits).mp compare
    have deep : r.1 ≤ b.depth := by
      apply Nat.le_of_not_gt
      intro bad
      apply safe.2
      rw [hit]
      exact short.mpr bad
    have eq : ref = r.2 := same.mpr deep
    exact ⟨deep,eq ▸ fits⟩
  have backward : Room r b → u = r.2 := by
    rintro ⟨deep,enough⟩
    have eq : ref = r.2 := same.mpr deep
    have fits : ref.pool.spent ≤ b.steps := by rw [eq];exact enough
    exact ((if_pos fits).mp compare).trans eq
  have exactRun : u = r.2 → Clear u := by
    intro eq
    rw [eq]
    exact clear _ _ _ _ _ _
  exact ⟨⟨forward,fun fit => exactRun (backward fit)⟩,⟨fun eq => forward (exactRun eq),backward⟩⟩

#print axioms wide
#print axioms clear
#print axioms joint
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
