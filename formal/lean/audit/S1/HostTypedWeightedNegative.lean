import HostTypedWeightedPacket

/-! Raising the extra lower bound to two leaves witnesses and
    termination intact. At x = 1 and y = z = 0, however, the
    successor call has 4(x−1) + (y+1) + z = 1. No certificate can
    prove all statements of this regenerated program. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem rankedChange : Groups.check (program "2") Addition.ranks = true := by cbv
theorem generatedChange : generate (program "2") = some (packet 2) := by cbv

theorem falseGoal : (∃ m, Follows (program "2") m) ∧
    ¬ Generated.AllGoals (program "2") (packet 2) := by
  letI : Meaning := Groups.model (program "2") Addition.ranks
  have follows := (Groups.interpreted rankedChange).1
  refine ⟨⟨_,follows⟩,?_⟩
  intro all
  let ρ : Valuation := fun v => if v = .free 0 .MathInt then .int 1 else .int 0
  let q := Term.bin .le (.int 2) (combined (dec tX) (inc tY) tZ)
  let g := under (weak tX tY tZ) q
  have claim := all _ follows (.obligation g.obligation)
    (List.mem_of_getElem? (i := 4) rfl)
  have good : ∀ v ∈ g.obligation.binders, Fit (program "2") false v.ty (ρ v.name) := by
    intro v inside
    simp only [g,under,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl <;> exact .math
  have holds : ∀ t ∈ g.obligation.hyps, t.holds (program "2") ρ := by
    intro t inside
    change t ∈ [zeroLe (double tX),zeroLe (double tY),zeroLe tZ,limit tX tY,
      .bin .gt tX (.int 0)] at inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl|rfl|rfl
    · exact (by decide : (0 : Int) ≤ 3)
    · exact (by decide : (0 : Int) ≤ 1)
    · exact (by decide : (0 : Int) ≤ 0)
    · exact (by decide : 1 ≤ Goal.high .U64)
    exact (by decide : (1 : Int) > 0)
  exact (by decide : ¬ (2 : Int) ≤ 1) (claim ρ good holds)

theorem rejectedChange {bs : List UInt8} (read : decodeAll bs = some (program "2"))
    (u : Groups.Scheme) (h : Table) (ws : Witnesses) (proof : Generated.Groups.Combinations.Certificate) (d n : Nat) :
    Generated.Groups.Combinations.verify bs u h ws proof d n = none := by
  cases pass : Generated.Groups.Combinations.verify bs u h ws proof d n with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨ok,_,_,_⟩ := Generated.Groups.Combinations.verified.mp pass
    have readBack := (Generated.Groups.accepted.mp (Generated.Groups.inspected.mp ok).1).1
    rw [read] at readBack
    obtain rfl := Option.some.inj readBack
    have gen := (Generated.Groups.Combinations.source pass).2.1
    rw [generatedChange] at gen
    obtain rfl := Option.some.inj gen
    exact False.elim (falseGoal.2 (Generated.Groups.Combinations.discharged pass))

#print axioms rankedChange
#print axioms generatedChange
#print axioms falseGoal
#print axioms rejectedChange
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
