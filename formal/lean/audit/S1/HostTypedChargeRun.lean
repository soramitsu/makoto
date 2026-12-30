import HostTypedChargeTick

/-! The exact clock from any scheduler state. All finite answer streams
    are covered, including interleaved tasks, terminal faults other than
    step exhaustion, and refused host actions. No scheduler invariant or
    single-task hypothesis is needed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)}

theorem trace (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (xs : List (Answer V)) :
    Trace s.pool.spent b (fun d => run cur p d c s xs) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨Nat.le_refl _, fun _ => ⟨Nat.le_max_left _ _,fun _ _ _ => rfl⟩⟩
  | cons a xs ih =>
    let u := tick cur p b c s a
    obtain ⟨first,atFirst⟩ := turn cur p b c s a
    obtain ⟨later,atEnd⟩ := ih u
    refine ⟨Nat.le_trans first later,fun ok => ?_⟩
    have progress : u.pool.stop ≠ .fault .steps := by
      intro bad
      have over : u.pool.stop ≠ .live := by simp [bad]
      apply ok
      change (run cur p b c u xs).pool.stop = .fault .steps
      rwa [Network.stopped _ _ _ _ _ _ over]
    obtain ⟨bound,eq⟩ := atFirst progress
    obtain ⟨last,rest⟩ := atEnd ok
    dsimp only at bound eq last
    change u.pool.spent ≤ max s.pool.spent b.steps at bound
    refine ⟨Nat.le_trans last (by omega),?_⟩
    intro d depth room
    change run cur p d c (tick cur p d c s a) xs = run cur p b c u xs
    rw [eq d depth (Nat.le_trans later room)]
    exact rest d depth room

theorem cutoff (ok : (run cur p b c s xs).pool.stop ≠ .fault .steps)
    (depth : other.depth = b.depth) (start : s.pool.spent ≤ other.steps) :
    let out := run cur p b c s xs
    let z := run cur p other c s xs
    if out.pool.spent ≤ other.steps then z = out else z.pool.stop = .fault .steps := by
  dsimp only
  obtain ⟨bound,eq⟩ := (trace cur p b c s xs).2 ok
  split
  · rename_i enough
    exact eq other depth enough
  rename_i low
  apply Classical.byContradiction
  intro shorter
  obtain ⟨smaller,otherEq⟩ := (trace cur p other c s xs).2 shorter
  dsimp only at smaller otherEq bound
  rw [Nat.max_eq_right start] at smaller
  have same := otherEq b depth.symm (by omega)
  rw [same] at low
  exact low smaller

#print axioms trace
#print axioms cutoff
end Makoto.S1.Cooperative.Network.Typed.Charge
