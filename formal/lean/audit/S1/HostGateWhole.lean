import HostGateExamples
import HostGateRows
import HostGateHelpers
import HostGateRun
import HostGateReserve

/-! Safety for both retry paths, total correctness for the two finite
    bodies, and all declaration and function questions on one Core. -/
namespace Makoto.S1.HostLive.StaticFlow.GateRun
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000

def verify (bs : List UInt8) :=
  GateRaw.Entry.verify bs && (WindowRows.decode bs).any fun p =>
    GateCover.verify p && GateRows.verify p && GateExamples.verify p &&
      GateHelpers.verify p && schedule p

theorem certified {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ GateCover.Cover p ∧
      GateRows.Rows p ∧ GateExamples.Examples p ∧
      ∀ [m : Meaning], @GateCover.Uniform m p ∧
        Machine.VC.whole Machine.VC.satisfies p (@GateCover.spec m) ∧
        ∀ next, @HostReserve.VC.Package.AllGoals m p next ∧
          @HostReserve.VC.Package.Correct m p next := by
  obtain ⟨entry,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp rest
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  simp only [Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨table,rows⟩,examples⟩,helpers⟩,timing⟩ := pass
  have cover := GateCover.verified table
  refine ⟨p,uniqueAt decoded,cover,GateRows.verified rows,GateExamples.verified examples,?_⟩
  intro m
  obtain ⟨draw,main⟩ := both entry (uniqueAt decoded) cover timing
  obtain ⟨test,accepts⟩ := GateHelpers.runs helpers
  have uniform := GateCover.certified cover draw main (GateCover.ofTotal test) (GateCover.ofTotal accepts)
  exact ⟨uniform,uniform.whole,GateCover.reserve cover uniform⟩

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.GateRun
