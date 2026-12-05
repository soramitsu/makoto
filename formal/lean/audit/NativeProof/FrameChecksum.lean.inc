import audit.NativeProof.FrameFootprint
import MakotoPkg.Defs
import Lean

namespace NativeProof.GeneratedFrame
open Makoto.Seq
open MakotoPkg.m_frame
open NativeProof.FrameFootprint

/-- The actual regenerated checksum reads precisely the final byte after
establishing the bounds and the complete byte domain. -/
theorem checksum_next (s : List Int) (a i : Int)
    (bytes : Domain s 0 255) (lo : 0 ≤ a) (mid : a ≤ i) (hi : i < len s) :
    sf_checksum s a (i+1) = sf_step (sf_checksum s a i) (get s i) := by
  have d : Domain s 0 255 ∧ 0 ≤ a ∧ a ≤ i+1 ∧ i+1 ≤ len s := ⟨bytes,lo,by omega,by omega⟩
  rw [sf_checksum.eq_1]
  unfold Domain at d
  simp only [dif_pos d, dif_neg (show i+1 ≠ a by omega), show i+1-1 = i by omega]

theorem checksum_first (s : List Int) (a : Int)
    (bytes : Domain s 0 255) (lo : 0 ≤ a) (hi : a ≤ len s) :
    sf_checksum s a a = 0 := by
  have d : Domain s 0 255 ∧ 0 ≤ a ∧ a ≤ a ∧ a ≤ len s := ⟨bytes,lo,by omega,hi⟩
  rw [sf_checksum.eq_1]
  unfold Domain at d
  rw [dif_pos d]
  split
  · rfl
  · contradiction

theorem checksum_shift (x y : List Int) (a b : Int) (n : Nat)
    (dx : Domain x 0 255) (dy : Domain y 0 255) (la : 0 ≤ a) (lb : 0 ≤ b)
    (ex : a+n ≤ len x) (ey : b+n ≤ len y)
    (equal : ∀ j : Nat, j < n → get x (a+j) = get y (b+j)) :
    sf_checksum x a (a+n) = sf_checksum y b (b+n) := by
  have domain : ∀ s ∈ [x,y], Domain s 0 255 := by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact dx
    · exact dy
  exact NativeProof.Source.fold_equal_slices sf_checksum 0 sf_step x y a b n
    (fun s h start => checksum_first s start (domain s h))
    (fun s h start last => checksum_next s start last (domain s h))
    la lb ex ey equal

/-- The four-argument production variant also carries an arbitrary u64 seed.
Its equation must preserve that exact argument at every recursive call. -/
theorem continued_equation (seed : Int) (range : 0 ≤ seed ∧ seed ≤ 18446744073709551615)
    (s : List Int) (a b : Int) (bytes : Domain s 0 255)
    (lo : 0 ≤ a) (mid : a ≤ b) (hi : b ≤ len s) :
    sf_continued seed s a b =
      (.atStart (.scalar fun _ _ => seed) (.pair sf_step .previous .last) : Expr Int).eval
        s a b (sf_continued seed s a (b-1)) := by
  have d : ((0 ≤ seed ∧ seed ≤ 18446744073709551615) ∧ Domain s 0 255) ∧
      (0 ≤ a ∧ a ≤ b ∧ b ≤ len s) := ⟨⟨range,bytes⟩,lo,mid,hi⟩
  unfold Domain at d
  rw [sf_continued.eq_1, dif_pos d]
  by_cases ending : b = a <;> simp [Expr.eval, ending]

theorem continued_preserves_interval (seed : Int) (range : 0 ≤ seed ∧ seed ≤ 18446744073709551615)
    (x y : List Int) (a : Int) (n : Nat)
    (dx : Domain x 0 255) (dy : Domain y 0 255) (same : len x = len y)
    (start : 0 ≤ a) (bound : a+n ≤ len x)
    (equal : ∀ j, a ≤ j → j < a+n → get x j = get y j) :
    sf_continued seed x a (a+n) = sf_continued seed y a (a+n) := by
  let body : Expr Int := .atStart (.scalar fun _ _ => seed) (.pair sf_step .previous .last)
  apply same_interval (sf_continued seed) body x y a n [] (by simp [body, Expr.Allowed]) same
    (by simp) _ bound equal
  intro s h b low high
  have bytes : Domain s 0 255 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact dx
    · exact dy
  exact continued_equation seed range s a b bytes start low high

open Lean in
run_cmd
  for n in [`NativeProof.GeneratedFrame.checksum_first, `NativeProof.GeneratedFrame.checksum_next,
      `NativeProof.GeneratedFrame.checksum_shift, `NativeProof.GeneratedFrame.continued_equation,
      `NativeProof.GeneratedFrame.continued_preserves_interval] do
    for a in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected assumption {a} in {n}"

end NativeProof.GeneratedFrame
