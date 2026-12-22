import LoanNestedFamily
import LoanNestedFinal
import LoanLengthsAll
import LoanControlReject

/-! Use both conjuncts of the type read from the second manifest, to
obtain the borrower guarantee and every loop safety condition. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
open Sequence.Certificates Sequence.Certificates.Link.Combined.Second
open Makoto.S1.CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem use_claims (accepted : actualInventory ∧ NestedReceipt.suffix)
    {p : Schema.Program} (read : Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Input) (o : Nat → Choice) :
    Sequence.Entire (Sequence.Demo.atIndex 1) ∧
    Good p 9 13 (argument n r.value) (contract n r.write.value) o := by
  have loans : Sequence.Claims.Obligations 1 := accepted.1
  exact ⟨Lengths.Use.viaObligations loans,
    substitution same_core linked_services declared .innerLoop parsed accepted.2 fit r o p read⟩

theorem published {p : Schema.Program}
    (read : Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Input) (o : Nat → Choice) :
    Bound16 ∧ ArithmeticChecks ∧ Sequence.Entire (Sequence.Demo.atIndex 1) ∧
    Good p 9 13 (argument n r.value) (contract n r.write.value) o := by
  obtain ⟨receipt,replay,claims,literal,_⟩ := closed_release
  exact ⟨receipt,replay,use_claims ⟨claims,literal⟩ read fit r o⟩

private def zero : Fixture.Row := ⟨0,0,0,0,0,0,0⟩
private def testInput : Input := ⟨zero,zero,zero,zero⟩
private def testFrame : Frame :=
  setSlot (setSlot (setSlot (argument 1 testInput.write.value)
    2 (some (.num .u8 0))) 3 (some (.num .u16 1))) 4 (some (.scalar (.flag true)))

private def allow : Goal
  | .normal | .jump false 0 => fun s => s 3 = some (.num .u16 1)
  | _ => fun _ => False

private theorem trial {code : Code} (ok : Join code) : vc fields code allow testFrame := by
  have h : Header 1 1 0 :=
    entry all_statements.2.1 testInput (by unfold Lengths.SourceValues.Octet; decide)
  have pass := iteration all_statements.2 testInput testInput h rfl
  exact ok (r := testInput) pass ⟨rfl,rfl,rfl,rfl⟩
    (fun _ _ state => state.2.2.2) (fun _ _ state => state.2.2.2)

theorem cannot_break : ¬ Join (.jump true 0) := fun ok => trial ok
theorem cannot_escape : ¬ Join (.jump false 1) := fun ok => trial ok
theorem cannot_return : ¬ Join (.stop none) := fun ok => (trial ok).2

theorem cannot_reset : ¬ Join (.run [.zero16 3]) := by
  intro ok
  have bad : some (Value.num .u16 0) = some (.num .u16 1) := (trial ok).2
  cases bad

theorem cannot_spin : ¬ Join (.loop [] 4 (.jump false 0)) :=
  fun ok => no_spin (s := testFrame) rfl (trial ok)

#print axioms use_claims
#print axioms published
#print axioms cannot_break
#print axioms cannot_escape
#print axioms cannot_return
#print axioms cannot_reset
#print axioms cannot_spin
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
