import HostTypedWeightedFixture

/-! Both definite domains are characterized at arbitrary mathematical
    integers. Neither the caller nor the executable example has to
    supply any evidence about a recursive invocation. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def upperBound : Form := ⟨Goal.high .U64,[-1,-1]⟩
def frontRows : Rows := [⟨1,[2]⟩,⟨1,[0,2]⟩,⟨0,[0,0,1]⟩,upperBound]
def backRows (k : Int) : Rows :=
  [⟨0,[1]⟩,⟨0,[0,1]⟩,⟨0,[0,0,1]⟩,upperBound,⟨-k,[4,1,1]⟩]

theorem front : requirements 16 forward (basis forward.params.length) = some frontRows := by cbv

theorem back : requirements 16 (backward "0") (basis (backward "0").params.length) =
    some (backRows 0) := by cbv

theorem acceptsFront (p : Schema.Program) (M : Meaning) (a b c : Int) :
    Admitted p M forward [a,b,c] ↔ Addition.FitsSum a b ∧ 0 ≤ c := by
  have sig : signature forward [a,b,c].length = true := by cbv
  rw [characterized sig front]
  simp [frontRows,upperBound,Holds,Form.run,Form.dot,Addition.FitsSum]
  <;> omega

theorem acceptsBack (p : Schema.Program) (M : Meaning) (a b c : Int) :
    Admitted p M (backward "0") [a,b,c] ↔ Addition.FitsSum a b ∧ 0 ≤ c := by
  have sig : signature (backward "0") [a,b,c].length = true := by cbv
  rw [characterized sig back]
  simp [backRows,upperBound,Holds,Form.run,Form.dot,Addition.FitsSum]
  <;> omega

theorem computes {m : Meaning} (eqs : Follows original m) {a b c : Int}
    (good : Addition.FitsSum a b) (nonneg : 0 ≤ c) :
    @Meaning.value m 0 [.int a,.int b,.int c] = .int (a+b-c) ∧
    @Meaning.value m 1 [.int a,.int b,.int c] = .int (a+b-c) := by
  have left := Weighted.value ordered reviewed eqs (i := 0)
    (g := forward) (f := result) rfl rfl (xs := [a,b,c]) (by cbv)
    ((acceptsFront _ _ a b c).mpr ⟨good,nonneg⟩)
  have right := Weighted.value ordered reviewed eqs (i := 1)
    (g := backward "0") (f := result) rfl rfl (xs := [a,b,c]) (by cbv)
    ((acceptsBack _ _ a b c).mpr ⟨good,nonneg⟩)
  have normal : Form.run [a,b,c] result = a+b-c := by
    simp [Form.run,result,Form.dot]
    <;> omega
  rw [normal] at left right
  exact ⟨left,right⟩

#print axioms front
#print axioms back
#print axioms acceptsFront
#print axioms acceptsBack
#print axioms computes
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
