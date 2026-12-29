import HostMixedReceiptModeled
import HostCodecDecl
import HostFiniteDivDecl
import HostLedgerProof
import HostWorkspaceRelease
import HostSearchExamples
import HostFilesRules
import HostPairRows
import HostFill

/-! Apply semantic rules to an individual regenerated obligation.
    The selected rule checks its own typed binders, hypotheses and
    claim. Any specification equations come from the same program
    whose interpretation is used in the conclusion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Grounded

open HostReserve.VC.Package

def bodies : List Derived.Rule := [Codec.rule,DivRem.rule,Ledger.rule]

def plain (g : Obligation) : Bool :=
  FilesRows.accepts FilesRows.files g ||
    (ArrayRecipe.Fill.rows ++ PairRows.rows).flatten.any fun r => ArrayRecipe.replay.check r g

def declarations (p : Schema.Program) (g : Obligation) : Bool :=
  (Law.lookup p 0 [0] Law.encodes && Law.lookup p 1 [0,1] Law.decodes && Codec.declaration g) ||
    (DivRem.recognized p && DivRem.declaration g) ||
    (Ledger.recognized p && DeclarationRows.accepts Ledger.Decl.recipes g) ||
    (WorkspaceModel.recognized p && DeclarationRows.accepts Workspace.recipes g)

def body (p : Schema.Program) (g : Obligation) : Bool :=
  (bodies.any fun r => r.check p g) || plain g ||
    (Search.recognized p && Search.rows.flatten.any (fun r => Search.check r g)) ||
    (WorkspaceModel.recognized p && WorkspaceRows.rows.flatten.any (fun r => WorkspaceRows.check r g))

variable [m : Meaning] {p : Schema.Program} {g : Obligation}

theorem directRule (yes : plain g = true) : g.Valid p := by
  simp only [plain,Bool.or_eq_true,List.any_eq_true] at yes
  rcases yes with ok | ⟨_,_,hit⟩
  · exact FilesRows.valid ok
  exact ArrayRecipe.replay.sound hit

theorem defined (eqs : Raw.Full.Goal.Follows p m) (yes : declarations p g = true) : g.Valid p := by
  simp only [declarations,Bool.or_eq_true,Bool.and_eq_true] at yes
  rcases yes with ((⟨⟨enc,dec⟩,codec⟩ | ⟨seen,div⟩) | ⟨recognized,ledger⟩) | ⟨defs,workspace⟩
  · exact Codec.validDeclaration eqs ⟨enc,dec⟩ codec
  · exact DivRem.declarationValid (DivRem.equations eqs seen) div
  · exact DeclarationRows.accepted eqs recognized ledger
  exact DeclarationRows.accepted eqs defs workspace

theorem applied (eqs : Raw.Full.Goal.Follows p m) (yes : body p g = true) : g.Valid p := by
  simp only [body,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at yes
  rcases yes with ((⟨r,_,ok⟩ | simple) | ⟨seen,r,_,goal⟩) | ⟨defs,r,_,ws⟩
  · exact r.sound eqs ok
  · exact directRule simple
  · exact Search.valid (Search.exactModel seen eqs) goal
  exact WorkspaceRows.valid (WorkspaceModel.Body.equations defs eqs) ws

end Receipts.Grounded

#print axioms Receipts.Grounded.directRule
#print axioms Receipts.Grounded.defined
#print axioms Receipts.Grounded.applied
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
