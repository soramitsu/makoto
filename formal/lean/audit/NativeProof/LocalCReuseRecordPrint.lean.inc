import LocalCSnapshotInputs

/-!
The serial increases across rows. The first two rows can issue four
distinct IDs, so a bound on live blocks does not bound the number in
the submitted decimal conversion. The actual formatted bytes are
derived separately for each public call.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory)
open LocalCRecord (lead number text)
open LocalCReleaseIds (Trace)
open LocalCSnapshot (sentInput submitted bytes)
open LocalCPrint (Allowed limit width format)

def keyText (id : Nat) := "{\"key\":" ++ toString id ++ ",\"value\":"

variable {m : Memory} {id : Nat}

theorem sendLead (bound : id ≤ 4) :
    Trace m (LocalCRecord.print false (lead id)) (LocalCRecord.print true (lead id))
      [submitted (lead id)] := by
  have valid : ∀ x ∈ lead id, Allowed x := by
    intro x hx
    simp only [lead,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp [Allowed,text]
    · simp only [Allowed]; omega
    · simp [Allowed,text]
  have fits : limit (lead id) < 4096 := by simp [lead,limit,width,text]
  exact sentInput _ (format valid).1 (Nat.lt_of_le_of_lt (format valid).2.2 fits)

theorem sendNumber (bound : id ≤ 4) :
    Trace m (LocalCRecord.print false (number id)) (LocalCRecord.print true (number id))
      [submitted (number id)] := by
  have valid : ∀ x ∈ number id, Allowed x := by
    intro x hx
    have eq : x = .decimal id := by simpa [number] using hx
    rw [eq,Allowed]
    omega
  have fits : limit (number id) < 4096 := by simp [number,limit,width]
  exact sentInput _ (format valid).1 (Nat.lt_of_le_of_lt (format valid).2.2 fits)

theorem textAppend (a b : String) : text (a ++ b) = text a ++ text b := by
  simp [text]

theorem leadBytes (bound : id ≤ 4) : bytes 3 [submitted (lead id)] = text (keyText id) := by
  rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 by omega)
    with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem numberBytes (bound : id ≤ 4) : bytes 3 [submitted (number id)] = text (toString id) := by
  rcases (show id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 by omega)
    with rfl | rfl | rfl | rfl | rfl <;> rfl

run_cmd do
  checkNativeProofAxioms ``sendLead
  checkNativeProofAxioms ``sendNumber
  checkNativeProofAxioms ``textAppend
  checkNativeProofAxioms ``leadBytes
  checkNativeProofAxioms ``numberBytes

end NativeProof.LocalCReuse
