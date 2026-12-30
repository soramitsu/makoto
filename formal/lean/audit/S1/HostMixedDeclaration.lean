import HostTaskCoverageWindows
import HostTranscriptDeclarations

/-! Keep refinement and definedness questions from the declaration
    transcript. The ordinary scalar proof still supplies each of these
    goals whenever it succeeds. The execution obligations are unchanged. -/

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {drivers : Drivers}
    {r : WindowsContracts.Route}

def Obligations (p : Schema.Program) (drivers : Drivers) : Prop :=
  (∃ m, Raw.Full.Goal.Follows p m) ∧ ∀ m, Raw.Full.Goal.Follows p m →
    @Package.TranscriptDeclarations m p ∧ ∀ next, @Coverage.AllGoals m p next drivers

def Certified (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  (∀ z, Raw.Represents bs z ↔ z = p) ∧
  (∃ m, Raw.Full.Goal.Follows p m) ∧ ∀ m, Raw.Full.Goal.Follows p m →
    @Package.TranscriptDeclarations m p ∧ ∀ next, @Coverage.Correct m bs p next drivers

theorem correct (dec : Raw.decodeAll bs = some p) (goals : Obligations p drivers) :
    Certified bs p drivers := by
  refine ⟨Raw.uniqueAt dec,goals.1,?_⟩
  intro m eqs
  obtain ⟨decl,all⟩ := goals.2 m eqs
  exact ⟨decl,fun n => @Coverage.table _ _ m n drivers dec (all n)⟩

theorem preserve (old : Coverage.Obligations p drivers) : Obligations p drivers := by
  refine ⟨old.1,?_⟩
  intro m eqs
  obtain ⟨decl,all⟩ := old.2 m eqs
  exact ⟨@Package.Declarations.transcript m p decl,all⟩

theorem preserveResult (old : Coverage.Certified bs p drivers) : Certified bs p drivers := by
  refine ⟨old.1,old.2.1,?_⟩
  intro m eqs
  obtain ⟨decl,all⟩ := old.2.2 m eqs
  exact ⟨@Package.Declarations.transcript m p decl,all⟩

theorem windows (ok : Coverage.release bs r = some p) (drivers : Drivers) :
    Obligations p drivers ∧ Certified bs p drivers := by
  obtain ⟨goals,done⟩ := (Coverage.windows ok).2 drivers
  exact ⟨preserve goals,preserveResult done⟩

#print axioms correct
#print axioms preserve
#print axioms preserveResult
#print axioms windows
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
