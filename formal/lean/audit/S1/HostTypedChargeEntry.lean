import HostTypedChargeCut

/-! Simultaneous source and program-counter replay from entry.
    The reference clock pays for the whole supplied stream. The
    result applies to all clocks at the chosen depth, including
    when the reference returned, deadlocked or rejected a request. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid : Nat} {seed : Seed}

/-- The exact resource boundary is the same on both cursors. At the
    boundary the entire final state is preserved. Below it, both end
    on the same answer with the same observation and one unpaid tick. -/
theorem fromEntry
    (ok : (run cur p b c (initial cur p fid seed) xs).pool.stop ≠ .fault .steps)
    (depth : other.depth = b.depth) :
    let ref := run cur p b c (initial cur p fid seed) xs
    let left := run cur p other c (initial cur p fid seed) xs
    let right := run Raw.source p other c (initial Raw.source p fid seed) xs
    ref.pool.spent ≤ b.steps ∧
    (if ref.pool.spent ≤ other.steps then
      left = ref ∧ right = observe cur ref
    else
      left.pool.stop = .fault .steps ∧ left.pool.spent = other.steps + 1 ∧
      right = observe cur left ∧ Cut cur p b other c (initial cur p fid seed) xs ∧
      Cut Raw.source p b other c (initial Raw.source p fid seed) xs) := by
  have first := (trace cur p b c (initial cur p fid seed) xs).2 ok
  have zero : (initial cur p fid seed : System C V).pool.spent = 0 := rfl
  have bound := first.1
  dsimp only at bound ⊢
  rw [zero,Nat.zero_max] at bound
  refine ⟨bound,?_⟩
  have seen := Network.execution cur p other c (initial cur p fid seed) xs
  rw [Network.start] at seen
  split
  · rename_i enough
    have same := first.2 other depth enough
    dsimp only at same
    exact ⟨same,by rw [← seen,same]⟩
  rename_i low
  have fault := cut ok depth (Nat.zero_le _) (Nat.lt_of_not_ge low)
  have original := Network.execution cur p b c (initial cur p fid seed) xs
  rw [Network.start] at original
  have right : Cut Raw.source p b other c (initial Raw.source p fid seed) xs := by
    apply cut _ depth (Nat.zero_le _)
    · rw [← original]
      exact Nat.lt_of_not_ge low
    · rw [← original]
      exact ok
  refine ⟨?_,?_,seen.symm,fault,right⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last,same⟩ := fault
    rwa [same]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,paid,_,same⟩ := fault
  rwa [same]

#print axioms fromEntry
end Makoto.S1.Cooperative.Network.Typed.Charge
