import HostMixedReceiptModeled
import HostCodecDecl
import HostFiniteDivRem
import HostWorkspace
import HostWorkspaceExamples
import HostSearchReturn
import EchoExamplePort
import EchoPortAssertions

/-! Prove expanded and computed questions from the original binders,
    hypotheses and claim. Recover required equations from decoded Core.
    For recursive workspace examples use a matching generated question
    and the sign of that same example, including the negative example. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Expansion
open HostReserve.VC.Package ExampleGoals

def exampleClaim (p : Schema.Program) (t : Term) : Bool :=
  WorkspaceExamples.declarations p && p.examples.any fun e =>
    (plan p e).any fun q => decide (t ∈ q.questions)

def maskClaim (p : Schema.Program) (t : Term) : Bool :=
  (Scalar.evaluate (Mask.reduced p t)).any Scalar.Answer.truth

def expanded (p : Schema.Program) (g : Obligation) : Bool :=
  (Law.lookup p 0 [0] Law.encodes && Law.lookup p 1 [0,1] Law.decodes && Codec.declaration g) ||
  Codec.accepts p g || DivRem.accepts p g || Mask.declaration p g ||
  maskClaim p g.claim ||
  (WorkspaceModel.recognized p && WorkspaceRows.check WorkspaceRows.r5_1 g) ||
  exampleClaim p g.claim ||
  (Search.recognized p && Search.searchRows.any fun r => Search.check r g)

def computed (p : Schema.Program) (g : Obligation) : Bool :=
  exampleClaim p g.claim || (EchoModel.check p && (EchoPortLiteral.inferred g ||
    decide (EchoExamples.port g.claim = some true)))

variable [m : Meaning] {p : Schema.Program} {g : Obligation} {t : Term}

theorem exampleValid (eqs : Raw.Full.Goal.Follows p m) (ok : exampleClaim p t = true)
    (ρ : Valuation) : t.holds p ρ := by
  simp only [exampleClaim,Bool.and_eq_true,List.any_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨defs,e,mem,q,atPlan,inPlan⟩ := ok
  obtain ⟨q',atPlan',all⟩ := WorkspaceExamples.verified eqs defs e mem
  cases Option.some.inj (atPlan.symm.trans atPlan')
  have yes := all ρ
  rw [← Scalar.sign atPlan,← ExampleGoals.meaning] at yes
  exact yes _ inPlan

theorem maskValid (eqs : Raw.Full.Goal.Follows p m) (ok : maskClaim p t = true)
    (ρ : Valuation) : t.holds p ρ := by
  obtain ⟨v,found,yes⟩ := (Option.any_eq_true ..).mp ok
  exact (Mask.reduceHolds eqs ρ t).mp ((Scalar.agrees (p := p) (ρ := ρ) found).2.mpr yes)

theorem expandedValid (eqs : Raw.Full.Goal.Follows p m) (ok : expanded p g = true) : g.Valid p := by
  simp only [expanded,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with ((((((⟨⟨enc,dec⟩,codec⟩ | body) | divrem) | mask) | literal) |
    ⟨defs,plus⟩) | ex) | ⟨sorted,r,_,yes⟩
  · exact Codec.validDeclaration eqs ⟨enc,dec⟩ codec
  · exact Codec.valid eqs body
  · exact DivRem.valid eqs divrem
  · exact Mask.declarationValid eqs mask
  · exact fun ρ _ _ => maskValid eqs literal ρ
  · exact WorkspaceRows.valid (WorkspaceModel.Body.equations defs eqs) plus
  · exact fun ρ _ _ => exampleValid eqs ex ρ
  exact Search.valid (Search.exactModel sorted eqs) yes

theorem computedValid (eqs : Raw.Full.Goal.Follows p m) (ok : computed p g = true) : g.Valid p := by
  simp only [computed,EchoModel.check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ex | ⟨⟨⟨_,decimal⟩,port⟩,pass⟩
  · exact fun ρ _ _ => exampleValid eqs ex ρ
  have model : EchoModel.Exact m := fun xs h =>
    ⟨EchoDecimal.value eqs decimal xs h,EchoPort.truth eqs decimal port xs h⟩
  rcases pass with assert | literal
  · exact EchoPortLiteral.valid model assert
  exact fun _ _ _ => (EchoExamples.portIff model literal).mpr rfl

end Receipts.Expansion

#print axioms Receipts.Expansion.expandedValid
#print axioms Receipts.Expansion.computedValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
