import LocalCRecordPrint

/-!
The two instances of fprintf(stderr, "%s%zu", ...) in record_snapshot
and release_ids have an empty string as the first separator. Keep that
argument in the retained call. Prove its zero contribution separately
because the usual piece bound gives every argument positive width.
-/
namespace NativeProof.LocalCRecordTail
open LocalCFrame (Memory)
open LocalStdioForward (Piece render)
open LocalCRecord (Runs text paired)
open LocalCPrint (Allowed output limit width format)

def pair (first : Bool) (id : Nat) : List Piece :=
  [.text (text (if first then "" else ",")),.decimal id]

theorem pairFits (first : Bool) (id : Nat) (size : id < 2^64) :
    render (pair first id) = some (output (pair first id)) ∧
    (output (pair first id)).length < 4096 := by
  have ok : Allowed (.decimal id) := by
    simp only [Allowed]
    omega
  cases first with
  | false =>
    have valid : ∀ x ∈ pair false id, Allowed x := by
      intro x hx
      simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · simp [Allowed,text]
      · exact ok
    have small : limit (pair false id) < 4096 := by simp [limit,pair,width,text]
    exact ⟨(format valid).1,Nat.lt_of_le_of_lt (format valid).2.2 small⟩
  | true =>
    have valid : ∀ x ∈ [Piece.decimal id], Allowed x := by
      intro x hx
      have eq : x = .decimal id := by simpa using hx
      exact eq.symm ▸ ok
    have small : limit [.decimal id] < 4096 := by simp [limit,width]
    exact ⟨by rfl,Nat.lt_of_le_of_lt (format valid).2.2 small⟩

theorem pairOK {m : Memory} (first : Bool) (id : Nat) (size : id < 2^64) :
    Runs m (LocalCRecord.print false (pair first id)) (LocalCRecord.print true (pair first id)) :=
  paired (.formatted (pairFits first id size).1 (pairFits first id size).2)

run_cmd do
  checkNativeProofAxioms ``pairFits
  checkNativeProofAxioms ``pairOK

end NativeProof.LocalCRecordTail
