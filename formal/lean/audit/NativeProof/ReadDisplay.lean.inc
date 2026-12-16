import DemoExecution
import ReadReserve

namespace NativeProof.ReadDisplay

open GetAllocation ReadReserve DemoExecution

-- Forget only the proof that the returned bytes fit in a slice.
def result : Read → Except Unit (Option Bytes)
  | .hit data => .ok (some data.val)
  | .miss => .ok none
  | .error => .error ()

def reaches (t : Table) (a : Answers) (r : Read) (n : Nat) : Prop :=
  ∃ k v, execute t key a k v = some (result r, n)

-- The demo's key is six bytes. A refusal consumes exactly one allocator
-- answer, even if no value in the table can be represented as a slice.
theorem refused (t : Table) (a : Answers) (r : Read) (n : Nat) (fail : a 0 = none) :
    reaches t a r n ↔ r = .error ∧ n = 1 := by
  have first : reserve key.length (a 0) = (false, 1) := by
    rw [fresh _ _ (by decide), fail]
    rfl
  cases r <;> cases hit : t.find (t.bucket key) key <;>
    simp [reaches, Bool.exists_bool, execute, trace, GetAllocation.expected, replay, first, result, hit, eq_comm]

-- A missing key and an empty value both consume just one answer.
-- Only the miss permits the caller to proceed to undo.
theorem missing (t : Table) (a : Answers) (ok : (a 0).isSome = true)
    (miss : t.find (t.bucket key) key = none) (r : Read) (n : Nat) :
    reaches t a r n ↔ r = .miss ∧ n = 1 ∧ display false r = (true, [45, 10]) := by
  have first : cost key.length (a 0) = (true, 1) := by
    change ((a 0).isSome, 1) = _
    rw [ok]
  unfold reaches
  rw [composition t key a _ (by decide) (by simp [miss])]
  cases r <;> simp [outcome, first, miss, result, displayCorrect, DemoExecution.expected, eq_comm]

theorem emptyValue (t : Table) (a : Answers) (ok : (a 0).isSome = true) (i : Nat)
    (hit : t.find (t.bucket key) key = some i) (empty : t.bytes (t.bucket key) i = [])
    (r : Read) (n : Nat) :
    reaches t a r n ↔ result r = .ok (some []) ∧ n = 1 ∧ display false r = (false, [10]) := by
  have first : cost key.length (a 0) = (true, 1) := by
    change ((a 0).isSome, 1) = _
    rw [ok]
  unfold reaches
  rw [composition t key a _ (by decide) (by simp [hit, empty])]
  have zero : cost 0 (a 1) = (true, 0) := rfl
  cases r <;> simp [outcome, first, hit, empty, zero, result, displayCorrect, DemoExecution.expected, eq_comm]
  exact fun h _ => h

-- Index allocator answers from the start of the middle lookup. Neither
-- the later undo reply nor the final read can affect this failure.
theorem refusedAfterDeletion (t : Table) (a : Answers) (r : Read) (n : Nat)
    (fail : a 0 = none) (ran : reaches t a r n)
    (later : Option Bool) (last : Read) :
    n = 1 ∧
    entry ⟨true, true, .hit ⟨green, greenValid⟩, some true, r, later, last⟩ =
      ⟨1, [.create, .put key [114,101,100], .put key green, .read key, .erase key, .read key],
       green ++ [10] ++ outOfMemory ++ [10]⟩ := by
  obtain ⟨rfl, count⟩ := (refused t a r n fail).mp ran
  exact ⟨count, failedReadAfterDeletion later last⟩

run_cmd do
  checkNativeProofAxioms ``refused
  checkNativeProofAxioms ``missing
  checkNativeProofAxioms ``emptyValue
  checkNativeProofAxioms ``refusedAfterDeletion

end NativeProof.ReadDisplay
