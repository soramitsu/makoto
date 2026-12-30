import HostTaskCoverageTable
import HostDeclared

/-! Tie source declarations, example questions, admissible executions
    and every meaning to the same decoded package. This does not assume
    that recursive declaration equations have a unique interpretation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC

variable {drivers : Drivers}

def Obligations (p : Schema.Program) (drivers : Drivers) : Prop :=
  (∃ m, Raw.Full.Goal.Follows p m) ∧
    ∀ m, Raw.Full.Goal.Follows p m → @Package.Declarations m p ∧
      ∀ next, @AllGoals m p next drivers

def Certified (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  (∀ z, Raw.Represents bs z ↔ z = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ∀ m, Raw.Full.Goal.Follows p m → @Package.Declarations m p ∧
      ∀ next, @Correct m bs p next drivers

theorem correct (dec : Raw.decodeAll bs = some p) (goals : Obligations p drivers) :
    Certified bs p drivers := by
  refine ⟨Raw.uniqueAt dec,goals.1,?_⟩
  intro m eqs
  obtain ⟨decl,all⟩ := goals.2 m eqs
  exact ⟨decl,fun n => @table _ _ m n drivers dec (all n)⟩

theorem preservePackage (dec : Raw.decodeAll bs = some p) (cert : Package.Certified bs p)
    (drivers : Drivers) : Obligations p drivers ∧ Certified bs p drivers := by
  have goals : Obligations p drivers := by
    refine ⟨cert.2.1,?_⟩
    intro m eqs
    obtain ⟨decl,all⟩ := cert.2.2 m eqs
    exact ⟨decl,fun n => @liftTable _ m n drivers (all n).1⟩
  exact ⟨goals,correct dec goals⟩

#print axioms correct
#print axioms preservePackage
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
