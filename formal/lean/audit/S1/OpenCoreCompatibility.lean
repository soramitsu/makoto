import OpenCoreLedger

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
namespace General

theorem sameTable (p : Schema.Program) (r : Calls.Rank) (i : Nat) (fs : List Schema.Func) :
    table p r 32 i fs = Structured.table p r i fs := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
    rw [table,Structured.table]
    simp only [ih]
    rfl

theorem sameGoals (p : Schema.Program) :
    regenerate p (ranks p 32) 32 = Structured.regenerate p := by
  unfold regenerate Structured.regenerate
  simp only [sameTable]
  rfl

theorem sameChecker (k : Model) (prelude : List UInt8) (pkg : Published.Package) :
    check (.general 32) k prelude pkg = check .structured k prelude pkg := by
  change (inspect 32 k prelude pkg).getD false =
    (Structured.Replay.inspect k prelude pkg).getD false
  unfold inspect Structured.Replay.inspect
  simp only [sameGoals]

#print axioms sameTable
#print axioms sameGoals
#print axioms sameChecker
end General
end Makoto.S1.CoreVC.Native.OpenCore
