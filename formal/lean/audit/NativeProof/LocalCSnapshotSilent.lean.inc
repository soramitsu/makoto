import LocalCSnapshotStream

/-!
An instrumented fragment that starts and ends related to the same
ordinary streams cannot contribute any public bytes. The conclusion
uses the measured execution even when it contains private logs.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Tree Eval Event Inserts Files Policy matchesFiles)
open LocalStdioEffects (logical)

theorem silent {α : Type} {v : Visible} {p : Policy} {q r : Tree α} {x : α}
    {m u : Memory} {f g w : Files} {d : Nat} {es : List Event}
    (ins : Inserts v q r) (exec : Eval p r m g x u w es)
    (before : matchesFiles f g) (after : matchesFiles f w) (pub : d < 4) :
    bytes d es = [] := by
  have fixed := (writtenBoth ins exec before after pub).1
  exact List.append_cancel_left (fixed.symm.trans (List.append_nil (logical (f d))).symm)

run_cmd checkNativeProofAxioms ``silent

end NativeProof.LocalCSnapshot
