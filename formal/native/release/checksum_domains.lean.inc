import CrcSpan
open Norito.Native.ReleaseCrc

def Readable (base size ptr count : Nat) : Prop :=
  0 < ptr ∧ base ≤ ptr ∧ 0 < count ∧ ptr + count ≤ base + size ∧ ptr + count < 2^64

theorem wrapperDomain {code : Array Nat} {pc helper : Nat}
    (decoded : decode code pc = some helper) (base lo hi size : Nat)
    (loan : base + size < 2^64) (nonnull : size > 0 → base > 0)
    (ordered : lo ≤ hi) (bounded : hi ≤ size) :
    ∀ dst src count, exec code pc base lo hi size = some (.tail helper dst src count) →
        dst = 0 ∧ Readable base size src count := by
  rw [validSpan decoded ordered bounded]
  intro dst src count h
  split at h
  · cases h
  · cases h
    unfold Readable
    have positive : size > 0 := by omega
    specialize nonnull positive
    omega

theorem fixtureDomain (sp depth displacement count : Nat)
    (frame : depth < sp ∧ sp < 2^64)
    (slice : count > 0 ∧ count ≤ displacement ∧ displacement ≤ depth) :
    Readable (sp-depth) depth (sp-displacement) count := by
  unfold Readable
  omega
