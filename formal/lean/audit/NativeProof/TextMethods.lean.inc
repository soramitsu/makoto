-- The view inherits the backing buffer's byte bounds. The specification
-- and the load at byte_at use the same length, including embedded zeroes.
namespace NativeProof.TextMethods
open MakotoPkg.m_string

theorem viewBytes : @string::string::String::view#d.refinement.1@ := by
  intro _ storage
  exact storage.2.2

run_cmd do
  checkNativeProofAxioms ``viewBytes

theorem byteAtIndex : @string::string::String::byte_at#d.spec_wf.1@ := by
  intro _ _ _ _ index inside _ _
  exact ⟨index.1, inside⟩

run_cmd do
  checkNativeProofAxioms ``byteAtIndex

theorem byteAtLoad : @string::string::String::byte_at#s0.bounds.1@ := by
  intro _ _ _ _ inside
  exact inside

run_cmd do
  checkNativeProofAxioms ``byteAtLoad

-- All three extensions occur after the failure arm returned. Follow the
-- reservation result through the temporary, the binding and the branch.
private theorem reserved {answer tmp room failed : Bool} {need capacity : Int}
    (success : answer = true → capacity ≥ need)
    (read : tmp = answer) (bind : room = tmp) (test : failed = !room)
    (branch : failed = false) : need ≤ capacity := by
  rw [test, bind, read] at branch
  exact success (by simpa using branch)

theorem cloneSpace : @string::string::String::try_clone#s11.precondition.1@ := by
  iterate 18 intro
  intro length _ _ same success _ write read bind test branch
  rw [write, same, ← length]
  exact reserved success read bind test branch

run_cmd do
  checkNativeProofAxioms ``cloneSpace

theorem fromSpace : @string::string::String::try_from#s11.precondition.1@ := by
  iterate 19 intro
  intro length _ _ same success _ write read bind test branch
  rw [write, same, ← length]
  exact reserved success read bind test branch

run_cmd do
  checkNativeProofAxioms ``fromSpace

theorem appendValid : @string::string::String::try_push_str#s8.precondition.1@ := by
  intro _ text _ _ buf _ _ _ _
  intro _ _ valid _ _ _ same _ _ write _ _ _ _
  rw [write]
  change sf_utf8 buf.elems ∧ sf_utf8 text
  rw [same]
  exact valid

run_cmd do
  checkNativeProofAxioms ``appendValid

theorem appendSpace : @string::string::String::try_push_str#s9.precondition.1@ := by
  iterate 12 intro
  intro length _ _ same success _ write read bind test branch _
  rw [write]
  dsimp only
  rw [same, ← length]
  exact reserved success read bind test branch

run_cmd do
  checkNativeProofAxioms ``appendSpace

end NativeProof.TextMethods
