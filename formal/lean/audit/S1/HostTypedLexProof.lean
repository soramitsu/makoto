import HostTypedLexRows
import HostTypedLexOutcome

/-! Prove the rows without a replay oracle. Both possible first drops
    are justified from positive branch facts. The last row succeeds
    exactly when the stated value equals the nested computation. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

variable {p : Schema.Program} {M : Meaning} {goal : String} {z : Int}

theorem major [Meaning] (yes : Bool) (b : Term) : (decrease yes (nextTerm tx) b).Valid p := by
  intro ρ _ given
  have pos : (positiveTerm tx).holds p ρ := given _ List.mem_cons_self
  change 0 < (tx.val p ρ).num at pos
  apply Or.inl
  change 0 ≤ (tx.val p ρ).num ∧ (tx.val p ρ).num - 1 < (tx.val p ρ).num
  omega

theorem minor [Meaning] : inner.Valid p := by
  intro ρ _ given
  have pos : (positiveTerm ty).holds p ρ := given _ (List.mem_cons_of_mem _ List.mem_cons_self)
  change 0 < (ty.val p ρ).num at pos
  apply Or.inr
  refine ⟨rfl,?_⟩
  change 0 ≤ (ty.val p ρ).num ∧ (ty.val p ρ).num - 1 < (ty.val p ρ).num
  omega

theorem final (eqs : Follows (fixture goal) M) :
    @Obligation.Valid M (fixture goal) (answer z) ↔ z = 1 := by
  constructor
  · intro proof
    have hit := proof (fun _ => .unit) (by simp [answer]) (by simp [answer])
    change @Meaning.value M 0 [.int 1,.int 1] = .int z at hit
    rw [result eqs] at hit
    exact congrArg Image.num hit.symm
  rintro rfl _ _ _
  exact result eqs

theorem valid : Generated.AllGoals (fixture "1") (packet 1) := by
  intro m eqs g member
  letI : Meaning := m
  rw [exactRows] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact major true _
  · exact minor
  · exact major false _
  exact (final eqs).mpr rfl

theorem invalid : ¬Generated.AllGoals (fixture "0") (packet 0) := by
  intro all
  have row := all _ (known "0") (.obligation (answer 0)) (by rw [exactRows]; simp)
  exact (by decide : (0 : Int) ≠ 1) ((final (known "0")).mp row)

#print axioms valid
#print axioms invalid
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
