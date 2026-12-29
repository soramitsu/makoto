import ControlBounds
open Norito.Release.Bounds Norito.Native.Flow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def env : Env := @0@
def imageTable : Table := @1@
theorem ranked : check env @2@ imageTable = true := by decide +kernel
def entryBounds : List (Nat × Nat) := [@3@]
theorem entryCosts : entryBounds.all (fun (pc, n) => 0 < n && creditAt imageTable pc == n) = true := by decide +kernel
theorem entryFinishes (pc n : Nat) (entry : (pc,n) ∈ entryBounds) (choices : Nat → Nat → Bool) :
    runs (program env @2@ imageTable) choices n [pc] = true := by
  have h := (List.all_eq_true.mp entryCosts) (pc,n) entry
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  apply finishes env @2@ imageTable ranked
  · simpa [valid, h.2] using h.1
  · simp [weight, h.2]
example : ((decode env @2@ @4@ @5@ @6@ 0x14000000).map (fits (creditAt imageTable) @7@)).getD false = false := by decide +kernel
