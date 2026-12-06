import audit.NativeProof.RawBounds
import audit.NativeProof.MixedReceipt

namespace NativeProof.BoundsReceipt
open EvidenceReplay MixedDeclarations RawGround

/-- The Rust bounds selector returns the one constant contradiction after it
establishes the claim. Here the raw expression must itself pass interval inference. -/
def route : Regenerate Bool where
  leaf := fun s proved => if s = .bounds ∧ proved then some [[[-1]]] else none
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def replay (ds : List Decl) (premises : Nat) (claim : Raw) (fuel : Nat)
    (kernel : DirectAffineGoal.Kernel) (kf : Nat) (read : Bytes → Option Cert)
    (expected : Expected) (bytes : Bytes) :=
  accept read EvidenceWire.canonical route (MixedReceipt.invoke kernel kf) expected
    (RawBounds.establish ds premises fuel claim) bytes

theorem selected (g : Bool) (c : Cert) (ms : List Matrix) (h : regen route g c = some ms) :
    c.translation = .bounds ∧ g = true := by
  cases tag : EvidenceSource.kind c.translation <;>
    simp only [regen,tag,route, Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := h; cases bad
  case leaf =>
    obtain ⟨_,_,_,_,_,_,ok⟩ := h
    split at ok <;> simp_all

theorem checked_bytes (ds : List Decl) (premises : Nat) (claim : Raw) (fuel : Nat)
    (kernel : DirectAffineGoal.Kernel) (kf : Nat) (read : Bytes → Option Cert)
    (expected : Expected) (bytes : Bytes) (ok : replay ds premises claim fuel kernel kf read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : Typed ds rho) :
    DirectFormula.original (fuel+1) claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  obtain ⟨c,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  have h := selected _ c ms success.regenerated
  exact RawBounds.established _ _ _ _ h.2 rho typed

end NativeProof.BoundsReceipt
