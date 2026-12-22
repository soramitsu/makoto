import LoanReadback

/-! Boundary cases for vector windows and checked callee replies. -/

namespace Makoto.S1.Loans.Regions.Controls

private def frame : Frame
  | 0 => some (.vector [.num .u8 10,.num .u8 20] 9)
  | 1 => some (.num .usize 0)
  | 2 => some (.num .usize 1)
  | 3 => some (.num .usize 2)
  | _ => none

private def exclusive (flag : Bool) : Loan := ⟨0,⟨0,[.range 1 2]⟩,true,flag⟩
private def shared : Loan := ⟨1,⟨0,[.index 2]⟩,false,false⟩
private def blank : Frame := fun _ => none
private def returns (xs : List Value) : Frame := setSlot blank 0 (some (.array xs))

theorem wrong_length (flag : Bool) :
    restore (returns []) [exclusive flag] frame = none ∧
    restore (returns [.unit,.unit]) [exclusive flag] frame = none := by
  cases flag <;> exact ⟨rfl,rfl⟩

theorem missing : restore blank [exclusive true] frame = none := by rfl

theorem false_endpoint :
    ¬Patch.Matches ⟨0,0,.window 1 2 1 2 [.unit],true⟩ frame (returns [.unit]) := by
  intro h
  have no : some 0 = some (1 : Nat) := h.1.1
  cases no

theorem capacity (flag : Bool) :
    (snapshot frame blank [exclusive flag,shared]).isSome = true ∧
    ((restore (returns [.num .u8 3]) [exclusive flag,shared] frame).bind (· 0)) =
      some (.vector [.num .u8 3,.num .u8 20] 9) := by
  cases flag <;> exact ⟨rfl,rfl⟩

theorem empty_at_end :
    let loan : Loan := ⟨0,⟨0,[.range 3 3]⟩,true,true⟩
    (snapshot frame blank [loan]).isSome = true ∧
      (restore (returns []) [loan] frame).bind (· 0) = frame 0 := by
  exact ⟨rfl,rfl⟩

theorem shared_ignored (out : Frame) : restore out [shared] frame = some frame := by rfl

theorem same_range :
    snapshot frame blank [exclusive true,⟨1,⟨0,[.range 1 2]⟩,true,true⟩] = none := by
  rfl

end Makoto.S1.Loans.Regions.Controls
