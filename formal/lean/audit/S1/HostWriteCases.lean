import HostWriteTyped

/-! Reuse a result slot, read an updated byte through an existing check,
    and exercise the conditions on the two ordinary store updates. -/
namespace Makoto.S1.HostLive.WriteCases
open Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def ticket : Ticket := ⟨1,[],3,2,1⟩
private def original : Store :=
  ⟨[empty,encode [1,2],boxed 91 (number 7 .U8),number 1 .Usize],[80],[ticket]⟩
private def errorReply : Host.State := ⟨-4095,[0,255]⟩
private def afterError := write original 0 (some 1) errorReply
private def successReply : Host.State := ⟨0,[255,1]⟩
private def afterSuccess := write afterError 0 (some 1) successReply

theorem error : Written original 0 (some 1) [1,2] errorReply afterError := by
  apply write_ok
  · exact availableFree (by rfl)
  · rintro j eq; cases eq; exact ⟨rfl,by decide⟩
  · rfl
  · decide

theorem reused : Written afterError 0 (some 1) [0,255] successReply afterSuccess := by
  apply write_ok (availableFree (availableAfter error))
  · rintro j eq; cases eq; exact ⟨error.buffer 1 rfl,by decide⟩
  · rfl
  · decide

/-- The same ticket reads the second byte of each result, including
    the error result. The unrelated box and retired identity survive. -/
theorem checkedReads :
    load original ⟨1,[.Index 3]⟩ = some (number 2 .U8) ∧
    load afterError ⟨1,[.Index 3]⟩ = some (number 255 .U8) ∧
    load afterSuccess ⟨1,[.Index 3]⟩ = some (number 1 .U8) ∧
    afterSuccess.inventory = [80,91] := by
  rw [reused.inventory,error.inventory]
  cbv <;> decide

theorem noBuffer :
    replace original 0 none ⟨-1,[]⟩ = some (write original 0 none ⟨-1,[]⟩) ∧
    (write original 0 none ⟨-1,[]⟩).locals[1]? = some (encode [1,2]) :=
  ⟨write_replace (old := []) (availableFree (by rfl)) (by simp) (by decide),rfl⟩

/-- Trying to reuse the index destination itself would remove its
    ticket. The preparation check must refuse that shape. -/
theorem stale :
    clear original 3 (some 1) = false ∧
    clear original 0 (some 3) = false ∧
    ((replace original 3 (some 1) errorReply).map Store.tickets) = some [] ∧
    (write original 3 (some 1) errorReply).tickets = [ticket] := by
  cbv

theorem refused :
    available original 2 = false ∧
    (replace original 4 (some 1) errorReply).isNone = true ∧
    (replace original 0 (some 4) errorReply).isNone = true ∧
    ¬Written original 0 (some 1) [1,2] ⟨0,[3]⟩ (write original 0 (some 1) ⟨0,[3]⟩) := by
  refine ⟨rfl,rfl,rfl,fun wrong => ?_⟩
  exact absurd wrong.bufferLength (by decide)

#print axioms error
#print axioms reused
#print axioms checkedReads
#print axioms noBuffer
#print axioms stale
#print axioms refused
end Makoto.S1.HostLive.WriteCases
