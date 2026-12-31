import HostTypedGuardedFixture

/-! A contradiction in a declared domain cannot make the package
    theorem vacuous. This rejection is independent of all certificate
    parameters, including any proposed witness values. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def impossibleClause : Clause := ⟨Fixture.test (.Binary .Lt x x),.SpecFile,sp⟩
def impossibleFn := {move "1" with requires := impossibleClause :: guards}
def impossibleSource := {original with specFns := [impossibleFn,back]}

theorem noInput (p : Schema.Program) (m : Meaning) (xs : List Int) :
    ¬ Admitted p m impossibleFn xs := by
  letI : Meaning := m
  intro pre
  have less := pre impossibleClause List.mem_cons_self
  simp only [impossibleClause,Fixture.test,mean,meanBinary,judgedYes,Goal.compared,intOp] at less
  exact Int.lt_irrefl _ less

theorem refused (t : Table) (ws : Witnesses) (n : Nat) :
    Guarded.review impossibleSource t ws n = false := by
  cases ok : Guarded.review impossibleSource t ws n with
  | false => rfl
  | true =>
    obtain ⟨xs,_,_,pre⟩ := Guarded.inhabited ok (i := 0) (g := impossibleFn) rfl
    exact False.elim (noInput _ _ xs (pre (Groups.model original Addition.ranks)))

theorem rejected {bs : List UInt8} (read : decodeAll bs = some impossibleSource)
    (u : Groups.Scheme) (h : Table) (ws : Witnesses) (d n : Nat) :
    Generated.Groups.Preconditions.verify bs u h ws d n = none := by
  cases pass : Generated.Groups.Preconditions.verify bs u h ws d n with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨ok,_,rows,_⟩ := Generated.Groups.Preconditions.verified.mp pass
    have readBack := (Generated.Groups.accepted.mp (Generated.Groups.inspected.mp ok).1).1
    rw [read] at readBack
    obtain rfl := Option.some.inj readBack
    rw [refused] at rows
    contradiction

#print axioms noInput
#print axioms refused
#print axioms rejected
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
