import HostTaskCoverageDeclared
import HostGateWhole

/-! The existing Gate byte check supplies the mixed contract for all
    its functions, including the random retry loop. A successful ordinary
    check excludes every scheduler handoff, so the result holds for
    any residual task driver. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


theorem gate (ok : GateRun.verify bs = true) :
    ∃ p, (∀ u, Raw.Represents bs u ↔ u = p) ∧ GateCover.Cover p ∧
      GateRows.Rows p ∧ GateExamples.Examples p ∧
      ∀ [m : Meaning], ∀ drivers next,
        @AllGoals m p next drivers ∧ @Correct m bs p next drivers := by
  obtain ⟨p,unique,cover,rows,examples,all⟩ := GateRun.certified ok
  obtain ⟨q,read,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  have dec : Raw.decodeAll bs = some q := by
    simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  cases (unique q).mp (Raw.represents dec)
  refine ⟨_,unique,cover,rows,examples,?_⟩
  intro m drivers next
  have orig := ((@all m).2.2 next).1
  have goals := @liftTable _ m next drivers orig
  exact ⟨goals,@table _ _ m next drivers dec goals⟩

#print axioms gate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
