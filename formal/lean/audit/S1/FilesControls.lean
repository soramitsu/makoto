import FilesKernel

/-! Positive and negative observations of the FILES read-at window. -/
namespace Makoto.S1.Files.Controls
open Host
set_option autoImplicit false

private def observe : Observe Unit := fun _ _ => []

private def returns (z : Int) (xs : Bytes) : Prop :=
  ∃ reply, Admitted observe (readAt ()) before reply ∧
    applyReply (readAt ()) before reply = ⟨z,xs⟩

/-- Nothing in the read-at contract makes the byte 37 follow from a
    successful read. The example's final comparison is a runtime check. -/
theorem alternatives : returns 1 [7,37,7] ∧ returns 1 [7,0,7] ∧
    returns 0 [7,1,7] ∧ returns (-4095) [7,255,7] := by
  simp only [returns,possible]
  exact ⟨⟨by decide,by decide,37,rfl⟩,⟨by decide,by decide,0,rfl⟩,
    ⟨by decide,by decide,1,rfl⟩,⟨by decide,by decide,255,rfl⟩⟩

/-- A changed byte outside the window is impossible even for an error. -/
theorem outsideWindow : ¬returns (-1) [8,37,7] ∧ ¬returns 1 [7,37,8] ∧
    ¬returns 1 [7,37] ∧ ¬returns 1 [7,37,7,7] := by
  simp [returns,possible]

theorem refused : ¬Admitted observe (readAt ()) before ⟨-4096,[0]⟩ ∧
    ¬Admitted observe (readAt ()) before ⟨2,[37]⟩ ∧
    ¬Admitted observe (readAt ()) before ⟨-1,[]⟩ ∧
    ¬Admitted observe (readAt ()) before ⟨1,[37,37]⟩ := by
  simp only [readIff]
  decide

end Makoto.S1.Files.Controls
