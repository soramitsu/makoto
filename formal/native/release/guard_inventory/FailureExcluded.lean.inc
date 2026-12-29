@0@import Lean
namespace Norito.Release.FailureImage
open Norito.Release.FailureFlow Norito.Release.Guards Norito.Native.Flow

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def imageCode : Code := @1@
theorem checked : imageCode.checked model := @2@
theorem verified : Verified model imageCode.reads := ⟨fun _ _ => imageCode.sound checked, validGate⟩
theorem releaseCannotAbort (entry : Nat) (admitted : entry ∈ starts)
    (run : Runs model imageCode.reads [entry] (pc::rest))
    (fetch : imageCode.reads pc w) (ordinary : model.gate pc = none) :
    Norito.Release.Bounds.decode model.env false 0 0 pc w ≠ some .abort := by
  apply noFailure verified run _ fetch ordinary
  simpa [Live] using List.all_eq_true.mp startsLive entry admitted
theorem neverAtFailure (entry : Nat) (initial : entry ∈ starts) (fatal : pc ∈ fatalSites) :
    ¬ Runs model imageCode.reads [entry] (pc::rest) := by
  intro run
  have live := reachableLive verified run (by simpa [Live] using List.all_eq_true.mp startsLive entry initial) pc (by simp)
  have dead := List.all_eq_true.mp deadSites pc fatal
  simp [live] at dead
open Lean in
run_cmd do
  for th in [``releaseCannotAbort, ``neverAtFailure, ``redirected] do
   for ax in ← collectAxioms th do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.FailureImage
