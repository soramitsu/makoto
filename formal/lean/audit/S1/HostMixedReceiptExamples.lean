import HostMixedReceiptCatalog

/-! Match a concrete example to an actual question of the decoded
    program. Use the generated polarity, including examples whose
    assertion must be false. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Grounded

open HostReserve.VC.Package

open ExampleGoals

def issued (p : Schema.Program) (t : Term) : Bool :=
  p.examples.any fun e => (questions p e).any fun qs => decide (t ∈ qs)

def examples (p : Schema.Program) : Bool :=
  (Search.recognized p && Search.examples p) ||
    (Law.lookup p 0 [0] Law.encodes && Law.lookup p 1 [0,1] Law.decodes && Codec.examples p) ||
    (DivRem.recognized p && DivRem.examples p) || Ledger.Decl.examples p ||
    WorkspaceExamples.declarations p ||
    ArrayExamples.declarations p

variable [m : Meaning] {p : Schema.Program} {t : Term}

theorem issuedAt (proved : Scalar.Verified p) (yes : issued p t = true) (ρ : Valuation) :
    t.holds p ρ := by
  simp only [issued,questions,List.any_eq_true,Option.any_eq_true,decide_eq_true_eq] at yes
  obtain ⟨e,inside,_,made,mem⟩ := yes
  obtain ⟨q,original,valid⟩ := proved e inside
  rw [original,Option.map_some] at made
  obtain rfl := Option.some.inj made
  apply (ExampleGoals.meaning q).mpr _ t mem
  rw [Scalar.sign original]
  exact valid ρ

theorem produced (eqs : Raw.Full.Goal.Follows p m) (yes : examples p = true) :
    Scalar.Verified p := by
  simp only [examples,Bool.or_eq_true,Bool.and_eq_true] at yes
  rcases yes with ((((⟨defs,search⟩ | ⟨⟨enc,dec⟩,codec⟩) | ⟨seen,div⟩) | ledger) | hit) | simple
  · exact Search.exampleSound (Search.exactModel defs eqs) search
  · exact Codec.examplesValid eqs ⟨enc,dec⟩ codec
  · exact DivRem.examplesValid (DivRem.equations eqs seen) div
  · exact Ledger.Decl.verified eqs ledger
  · exact WorkspaceExamples.verified eqs hit
  exact ArrayExamples.verified simple

end Receipts.Grounded

#print axioms Receipts.Grounded.issuedAt
#print axioms Receipts.Grounded.produced
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
