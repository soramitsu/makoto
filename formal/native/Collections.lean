import Lean

namespace Norito.Native.Collections

-- Checked calls return next <= end on all layouts. The acceptance threshold
-- uses floor division by the minimum byte length of one whole entry.
theorem room_nonwrapping (next end_ len : Nat) (hn : next ≤ end_) (he : end_ ≤ len)
    (hw : len < 2^64) (count : Nat) (fit : count ≤ end_-next) :
    next+count ≤ end_ ∧ next+count < 2^64 := by omega

theorem entry_minimum (fixed map : Bool) :
    2^((if fixed then 3 else 0)+(if map then 1 else 0) : Nat) =
      (if fixed then 8 else 1)*(if map then 2 else 1) := by
  cases fixed <;> cases map <;> decide

theorem entry_limit (room count shift : Nat) :
    (count ≤ room >>> shift) ↔ (count ≤ room / 2^shift) := by rw [Nat.shiftRight_eq_div_pow]

theorem count_decrement (left : Nat) (h : left ≠ 0) :
    1 ≤ left ∧ left-1 < left := by omega

theorem advance_test (left last end_ : Nat) (positive : left ≠ 0) :
    (if left-1=0 then last=end_ else last<end_) ↔
      (if left=1 then last=end_ else last<end_) := by
  have same : left-1=0 ↔ left=1 := by omega
  simp [same]

-- 0 is a bounded byte span, 1 through 3 open counts, 4 reads an element
-- and 5 reads a map pair. Project the accepted result and exact callee count.
def transition (kind : Nat) (map_ ok second over zero atEnd : Bool) (left : Nat) : Nat :=
  if kind < 4 then
    2 + (ok && !over && (kind==0 || !zero || atEnd)).toNat
  else
    let runs := (map_ == (kind==5)) && left>0
    let two := runs && kind==5 && ok
    let success := runs && ok && (kind==4 || second) && (atEnd == (left==1))
    success.toNat + 2*(runs.toNat + two.toNat)

end Norito.Native.Collections
