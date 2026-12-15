import CaptureLoop
import CaptureTrait

/-!
Negative controls for the projected driver. Missing bytes are
interpreter faults. These checks are independent of the source
receipt errors reported by a successfully entered closure.
-/
namespace NiuePay.A64.Deferred.Capture.Controls
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem missingKind {m : Memory} {p : Word} (miss : m (offset p 120) = none)
    (fuel : Nat) (v : Vectors) (ops : List Store) (left : Word) :
    drive ops m (fuel+1) (p+64) left v = none := by
  rw [drive]
  split
  · rfl
  · rw [BitVec.add_sub_cancel, loadRow, miss]
    rfl

theorem missingHigh {m : Memory} {p : Word}
    (miss : m (offset (offset p 88) 7) = none) : loadRow m p = none := by
  cases kind : m (offset p 120) with
  | none => rw [loadRow,kind]; rfl
  | some k =>
    cases read : read64 m (offset p 88) with
    | none => rw [loadRow,kind,read]; rfl
    | some w =>
      rw [read64] at read
      simp [bind, miss] at read

theorem countdownFault (m : Memory) (v : Vectors) (p : Word) (fuel : Nat)
    (left : Word) (h : left ≠ 0) :
    drive stores m 0 p left v = none ∧ drive stores m (fuel+1) p 0 v = none := by
  constructor
  · rw [drive, if_neg h]
  · rw [drive, if_pos rfl]

theorem missingPair {m : Memory} {s : Word} (miss : read64 m (offset s 504) = none)
    (ro : Memory) (lr : Word) (x : Regs) : dispatch ro s lr x m = none := by
  cases read : read64 m (offset s 496) <;> rw [dispatch,read] <;> simp [miss]

theorem missingMethod {s : Word} (space : Space s) (table : Word) (m : Memory)
    (x : Regs) (lr : Word) :
    dispatch (fun _ => none) s lr x (stage s table m) = none := by
  have a : read64 (stage s table m) (offset s 496) = some (captured s) :=
    staged space _ _ 3 (by decide)
  have b : read64 (stage s table m) (offset s 504) = some table :=
    staged space _ _ 4 (by decide)
  simp only [dispatch, a, b, Option.bind_eq_bind, Option.bind_some]
  rfl

#print axioms missingKind
#print axioms missingHigh
#print axioms countdownFault
#print axioms missingPair
#print axioms missingMethod
end NiuePay.A64.Deferred.Capture.Controls
