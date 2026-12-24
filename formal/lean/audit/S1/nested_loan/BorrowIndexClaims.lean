import BorrowClaims

/-! The generated obligations are the original quantified statements.
The final literal changes in exactly two of them. All earlier assumptions
must hold on a concrete argument to prove that the test is necessary. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Claims

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem sufficient {k : Nat} (small : k < 6) : Obligations k := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold goal1; intros; omega
  · unfold goal2; intros; omega
  · unfold goal3; intros; omega
  · unfold goal4; intros; omega
  · unfold goal5; intros; omega
  · unfold goal6; intros; omega
  · unfold goal7; intros; omega
  · unfold goal8; intros; omega
  · unfold goal9; intros; simp [Makoto.Seq.len,Makoto.V2.list_slice] at *; omega
  · unfold goal10; intros; simp [Makoto.Seq.len,Makoto.V2.list_slice] at *; omega
  · unfold goal11; intros; omega
  · unfold goal12
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ updated
    rw [updated]
    omega
  · unfold goal13
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ updated
    rw [updated]
    intros
    omega
  · unfold goal14; intros; omega
  · unfold goal15; intros; omega
  · unfold goal16; intros; omega

private def zeros : List Int := [0,0,0,0,0,0]
private def sample : MakotoPkg.m_main.T_Pair := ⟨⟨zeros,0⟩,⟨zeros,0⟩⟩

private theorem valid : ∀ i : Int, 0 ≤ i → i < 6 →
    0 ≤ Makoto.Seq.get zeros i ∧ Makoto.Seq.get zeros i ≤ 255 := by
  intro i lo hi
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem necessary {k : Nat} (h : Obligations k) : k < 6 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := h
  let row := And.intro (show Makoto.Seq.len zeros = 6 from rfl) valid
  let flag : 0 ≤ (0 : Int) ∧ (0 : Int) ≤ 255 := by decide
  have typed := And.intro (And.intro row flag) (And.intro row flag)
  have result := bound sample sample sample sample 0 sample 0 0 sample sample sample
    typed typed typed rfl rfl flag rfl typed rfl (by decide) (by decide)
    rfl flag rfl typed typed rfl
  change (k : Int) < 6 at result
  omega

theorem bounds (k : Nat) : Obligations k ↔ k < 6 := ⟨necessary,sufficient⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence.Claims
