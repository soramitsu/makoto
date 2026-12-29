import ProtectedNoFailure
import Lean
open Norito.Release.FailureImage Norito.Release.FailureFlow Norito.Release.LinkedGuards Norito.Release.LinkedImage
namespace Norito.Release.CallComposition
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
def linkedEntries : List Nat := [@0@]
def linkedFailurePCs : List Nat := [@1@]
def failureWords : List (Nat × Nat) := [@2@]
theorem entriesMatch : starts = linkedEntries := by decide +kernel
theorem failuresMatch : fatalSites = linkedFailurePCs := by decide +kernel
theorem epiloguesMatch : gates.map (fun g => (g.pc, g.spill.toNat)) = [@3@] := by decide +kernel
theorem fatalCalls : failureWords.all (fun w => word w.1 imageCode == some w.2 &&
    decide (Norito.Release.Bounds.decode model.env false 0 0 w.1 w.2 = some .abort)) = true := by decide +kernel
theorem excluded (entry pc : Nat) (rest : List Nat) (initial : entry ∈ linkedEntries) (fatal : pc ∈ linkedFailurePCs) :
    ¬ RealRun model imageCode [entry] (pc::rest) := by
  rw [← entriesMatch] at initial
  rw [← failuresMatch] at fatal
  exact protectedNoFailure entry initial fatal
open Lean in
run_cmd do
  for th in [``excluded, ``epiloguesMatch, ``fatalCalls] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected proof dependency {ax}"
end Norito.Release.CallComposition
