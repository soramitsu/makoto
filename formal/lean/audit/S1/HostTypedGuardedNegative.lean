import HostTypedGuardedPacket

/-! A decreasing call is not necessarily an admissible call.
    At (1,1) the changed transfer calls the other function at
    (-1,3), violating its first precondition. The original rank
    check still passes, as does the caller's own precondition. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

@[cbv_eval] theorem parseTwo : "2".toInt? = some 2 := Int.toInt?_repr 2

theorem rankedChange : Groups.check (source "2") Addition.ranks = true := by cbv

theorem generatedChange : generate (source "2") = some (packet 2) := by cbv

theorem invalidCall (m : Meaning) :
    Admitted (source "2") m (move "2") [1,1] ∧ ¬ Admitted (source "2") m back [-1,3] := by
  rw [admission _ _ _ rfl rfl,admission _ _ _ rfl rfl]
  exact ⟨⟨by decide,by decide,by decide⟩,fun bad => (by decide : ¬ (0 : Int) ≤ -1) bad.1⟩

theorem falseGoal : (∃ m, Follows (source "2") m) ∧
    ¬ Generated.AllGoals (source "2") (packet 2) := by
  letI : Meaning := Groups.model (source "2") Addition.ranks
  have follows := (Groups.interpreted rankedChange).1
  refine ⟨⟨_,follows⟩,?_⟩
  intro all
  let ρ : Valuation := fun _ => .int 1
  let q := Term.bin .le (.int 0) (.bin .sub lhs (.int 2))
  have claim := all _ follows (.obligation (under q).obligation) (by
    change Ukehi.Claim.obligation (under q).obligation ∈
      Ukehi.Claim.obligation (under q).obligation :: _
    exact List.mem_cons_self)
  have good : ∀ v ∈ (under q).obligation.binders, Fit (source "2") false v.ty (ρ v.name) := by
    intro v inside
    simp only [under,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl <;> exact .math
  have holds : ∀ t ∈ (under q).obligation.hyps, t.holds (source "2") ρ := by
    intro t inside
    change t ∈ [.bin .le (.int 0) lhs,.bin .le (.int 0) rhs,
      .bin .le (.bin .add lhs rhs) (.int (Goal.high .U64)),.bin .gt lhs (.int 0)] at inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl|rfl
    · exact (by decide : (0 : Int) ≤ 1)
    · exact (by decide : (0 : Int) ≤ 1)
    · exact (by decide : 2 ≤ Goal.high .U64)
    exact (by decide : (1 : Int) > 0)
  exact (by decide : ¬ (0 : Int) ≤ 1-2) (claim ρ good holds)

theorem rejectedChange {bs : List UInt8} (read : decodeAll bs = some (source "2"))
    (u : Groups.Scheme) (h : Table) (ws : Witnesses) (d n : Nat) :
    Generated.Groups.Preconditions.verify bs u h ws d n = none := by
  cases pass : Generated.Groups.Preconditions.verify bs u h ws d n with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨ok,_,_,_⟩ := Generated.Groups.Preconditions.verified.mp pass
    have readBack := (Generated.Groups.accepted.mp (Generated.Groups.inspected.mp ok).1).1
    rw [read] at readBack
    obtain rfl := Option.some.inj readBack
    have gen := (Generated.Groups.Preconditions.source pass).2.1
    rw [generatedChange] at gen
    obtain rfl := Option.some.inj gen
    exact False.elim (falseGoal.2 (Generated.Groups.Preconditions.discharged pass))

#print axioms rankedChange
#print axioms generatedChange
#print axioms invalidCall
#print axioms falseGoal
#print axioms rejectedChange
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
