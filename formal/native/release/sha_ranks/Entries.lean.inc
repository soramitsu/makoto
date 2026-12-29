import ShaStreamCost
import FinalizeProgress
@0@
open Norito.Native.Flow Norito.Native.ShaStream Norito.Release.ShaEntry
namespace CompleteShaEntries
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def env : Env := ⟨#[@1@],#[@2@],#[@3@],#[@4@]⟩
def IsFinalizer (pc cost : Nat) := pc = @1@ ∧ cost = @5@ ∧
  FinalizeProgress.raw = #[@6@] ∧
  FinalizeProgress.Done @1@ @5@
theorem finalizerBound : IsFinalizer @1@ @5@ :=
  ⟨rfl,rfl,by decide +kernel,FinalizeProgress.finalizeFinishes⟩
@7@end CompleteShaEntries
