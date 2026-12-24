import LoanLengthsControl
import BorrowIndex

/-! The seven nontrivial fixed-length sites in the nested benchmark.
The residual proof does not use those receipts. It is parametric in their
contents, and verifies the unchanged work between calls for every input. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Merged
open Fixture Example Sequence Sequence.Demo Calls
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

structure Batch where
  g4 : Ticket
  g5 : Ticket
  g7 : Ticket
  g11 : Ticket
  g12 : Ticket
  g13 : Ticket
  g14 : Ticket

def oracle (b : Batch) : Oracle
  | 6,0 => some b.g4
  | 6,1 => some b.g5
  | 6,2 => some b.g7
  | 7,3 => some b.g11
  | 7,7 => some b.g12
  | 7,8 => some b.g13
  | 8,0 => some b.g14
  | _,_ => none

theorem relay (b : Batch) (x y u v : Row) :
    residual good 7 relaySig (oracle b 7) (relayBlock 1) (middle x y u v) := by
  rw [relayBlock,residual]
  refine ⟨middle x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro t h
  have snap : forecast good fanPlan (middle x y u v) = some (first x y u v) := by rfl
  cases snap.symm.trans h
  rw [residual]
  refine ⟨second x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro q h
  have next : forecast good fanPlan (second x y u v) = some (restored x y u v) := by rfl
  cases next.symm.trans h
  rfl

theorem remaining (b : Batch) : Remaining good (oracle b) := by
  intro i f lookup s init
  match i with
  | 5 =>
    cases lookup
    exact leaf (reheader (d := good.toWorld) init rfl)
  | 6 =>
    cases lookup
    obtain ⟨x,y,rfl⟩ :=
      callerInputs (copy := true) (reheader (d := good.toWorld) init rfl)
    let saved := (Calls.run good.types (header (caller 2 2)) (oracle b 6)
      (caller 2 2).setup (input x y)).getD (input x y)
    exact ⟨saved,header (helper true),rfl,rfl,rfl,fun _ _ => rfl⟩
  | 7 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := relayInputs init
    exact relay b x y u v
  | 8 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs (reheader (d := good.toWorld) init rfl)
    let saved := setSlot (setSlot (outerInput x y u v) 1 (some (.num .usize 1))) 2
      (some (.num .usize 0))
    exact ⟨saved,relaySig,rfl,rfl,rfl,fun _ _ => rfl⟩
  | 9 => cases lookup; rfl
  | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction

end Makoto.S1.Loans.Nested.Borrow.Lengths.Merged
