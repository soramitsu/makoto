import DataCallGenericTracks
import DataCertSteps

/-! One canonical program. No call permission, semantic or proof-row
    premise remains for any indices satisfying the input contract. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def wire : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode program) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

theorem decoded : decodeAt 256 wire = some program := by evaluate

theorem certified {xs : List UInt8} {i j : Nat} (h : Input xs i j) (b : Budget) (n : Nat) :
    (∀ q, Represents wire q ↔ q = program) ∧
    ((∃ out, entryAt 256 wire 1 (values xs i j) b n = .success out ∧
        Ensures program 1 (values xs i j) b n out ∧ Lengths program caller (values xs i j) out) ∨
      ∃ why k ticks, entryAt 256 wire 1 (values xs i j) b n = .rejected why k ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine Separation.fromBytes (points := [call i j]) (code := code) decoded accepted rfl rfl
    (admissible h) ?_ (fun _ m begins => tracks h m begins)
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact (valid i j).mpr h.apart

#print axioms decoded
#print axioms certified
end Makoto.S1.Raw.Full.Calls.Separation.Generic
