import DataCallScanVerify
import DataCallScanExample

/-! Test the decision procedure on both checked signatures and the
    boundaries of the fixed array. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace FixedSwap

theorem passes (bad : Bool) : Scan.verify (program bad) = !bad := by
  unfold Scan.verify Scan.goals
  rw [accepted,scanned]
  cases bad <;> rfl

def changed (g : Func) := {program false with fns := [g,caller false]}

open Generic.Published (builtin)

theorem missing : Scan.records (changed {builtin with requires := builtin.requires.drop 1}) = false := by
  rfl

theorem modes : Scan.records (changed {builtin with params := [⟨0,.Ref⟩,⟨1,.Value⟩,⟨2,.Value⟩]}) =
    false := by rfl

theorem swapped : Scan.records (changed {builtin with requires := builtin.requires.reverse}) = false := by
  rfl

theorem noFact : Scan.proves {(site false).sym.raise 0 .precondition (bound 0) with hyps := []} = false := by
  rfl

#print axioms passes
#print axioms missing
#print axioms modes
#print axioms swapped
#print axioms noFact
end FixedSwap
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
