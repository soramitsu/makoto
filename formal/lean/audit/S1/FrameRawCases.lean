import FrameRawLimit
import FrameSlotControls

/-! Exercise nested mutable calls, faults and the common-tag requirement. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Cases
open Frames.Controls
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem returns (answer : Bool) :
    verdict (program answer) 15 (Storage.start root args) = some (9,answer) := by
  cases answer <;> rfl'

theorem short : verdict (program true) 14 (Storage.start root args) = none := by rfl'

theorem nested : Terminates (driver (program true) root) (Storage.start root args) :=
  completed (returns true)

theorem overflow :
    value #[] (.binary .add (.number .word (2^64-1)) (.number .word 1)) = none := by
  decide +kernel

theorem underflow :
    value #[] (.binary .sub (.number .size 0) (.number .size 1)) = none := by
  decide +kernel

theorem shift :
    value #[] (.binary .shr (.number .word 1) (.number .shift 64)) = none := by
  decide +kernel

theorem zero :
    value #[] (.binary .div (.number .word 1) (.number .word 0)) = none := by
  decide +kernel

theorem stale :
    value #[some (.words [1]),some (.number .size 1)] (.load ⟨0,some 1⟩) = none := rfl

def cross : TExpr := .binary .eq (.number .size 1) (.number .word 1)

/-- The source compares distinct tags. The typed checker requires a
    common tag. Erasure would identify these two values. -/
theorem wrong :
    value #[] cross = some (.flag false) ∧ cross.infer [] = none ∧
    (RuntimeEval.eval #[] cross).map Subtype.val = none ∧
    expr #[] cross.erase = some (.flag true) := by decide +kernel

end Cases

end NativeProof.Frames.Raw
