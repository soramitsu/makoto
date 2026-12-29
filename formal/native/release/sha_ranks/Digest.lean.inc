import ShaEntryProgress
import Sha512FinalProgress
open Norito.Native.Flow Norito.Native.ShaStream Norito.Release.ShaEntry
namespace CompleteSha512Digest
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def env : Env := ⟨#[@1@],#[@2@],#[@3@],#[@4@]⟩
def IsFinalizer (pc cost : Nat) : Prop := pc = @1@ ∧
  Sha512FinalProgress.raw = #[@6@] ∧
  ∀ (tag : Fin 4) (capacity consumed : BitVec 64) (stable : Bool),
    ∃ r, Sha512FinalProgress.Runs Sha512FinalProgress.machine
      (Sha512FinalProgress.classify tag capacity consumed stable) Sha512FinalProgress.initial r ∧ r.cost ≤ cost
theorem finalizerBound : IsFinalizer @1@ @5@ := by
  refine ⟨rfl, by decide +kernel, ?_⟩; intro tag cap consumed stable
  obtain ⟨r, path, time, _, _⟩ := Sha512FinalProgress.nativeFinishes tag cap consumed stable
  exact ⟨r,path,time⟩
@7@end CompleteSha512Digest
#print axioms CompleteSha512Digest.E@0@.entryFinishes
