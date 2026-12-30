import HostTypedHeightOracle

/-! Preserve both minimum budgets when erasing a cursor. For the
    infinite stream result the same numbers then classify invocation
    on each interpreter, with no agreed depth as a hypothesis. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}
variable [DecidableEq V] {fid : Nat} {seed : Seed} {read : Nat → Answer V}

theorem transferred (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    let r := target cur p c fid seed xs
    let t := target Raw.source p c fid seed xs
    Room r (least t) ∧ Room t (least r) ∧ r.1 = t.1 ∧ observe cur r.2 = t.2 := by
  let r := target cur p c fid seed xs
  let t := target Raw.source p c fid seed xs
  have execute : ∀ b, observe cur (run cur p b c (initial cur p fid seed) xs) =
      run Raw.source p b c (initial Raw.source p fid seed) xs := by
    intro b
    rw [Network.execution,Network.start]
  have move : ∀ b, Room t b ↔ Room r b := by
    intro b
    rw [← (joint Raw.source p b c fid seed xs).1,← (joint cur p b c fid seed xs).1,← execute]
    rfl
  have a := (move (least t)).mp (enough t)
  have b := (move (least r)).mpr (enough r)
  have same := execute (least r)
  rw [paid,(joint Raw.source p _ c fid seed xs).2.mpr b] at same
  exact ⟨a,b,Nat.le_antisymm a.1 b.1,same⟩

theorem both (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) :
    ((∀ n, let r := atTime cur p c fid seed read n
      r.2.pool.stop = .live ∧ n ≤ 8*r.2.pool.spent+2) ∧
      ∀ b, ¬Clear (invoke cur p c fid seed read b) ∧
        ¬Clear (invoke Raw.source p c fid seed read b)) ∨
    ∃ r, Stable cur p c fid seed read r ∧
      Stable Raw.source p c fid seed read (r.1,observe cur r.2) := by
  rcases alternative cur p c fid seed read with ⟨live,exhaust⟩ | ⟨r,last⟩
  · refine .inl ⟨fun n => ⟨live n,rate (live n)⟩,?_⟩
    intro b
    refine ⟨exhaust b,?_⟩
    unfold invoke
    rw [← Stream.results cur]
    exact exhaust b
  refine .inr ⟨r,last,?_⟩
  refine ⟨last.1,last.2.1,?_⟩
  intro b
  have same := Stream.results cur p b.depth c fid seed read b.steps
  change observe cur (invoke cur p c fid seed read b) = invoke Raw.source p c fid seed read b at same
  rw [← same]
  obtain ⟨paid,exactRun⟩ := last.2.2 b
  refine ⟨paid,⟨?_,fun fit => congrArg (observe cur) (exactRun.mpr fit)⟩⟩
  intro hit
  apply paid.mp
  change Clear (observe cur (invoke cur p c fid seed read b))
  rw [hit]
  exact last.1

#print axioms transferred
#print axioms both
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
