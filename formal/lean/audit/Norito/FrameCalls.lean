import Lean

/-! Call-domain closure for the decoded frame and literal paths. Offsets and
sizes below are the unsigned values used by the call traces. The machine checks
the equations for every pointer, count and descriptor at its actual call site. -/
namespace Norito.FrameCalls

abbrev W := BitVec 64

theorem room (at_ n len : W) (cursor : at_ ≤ len) (fits : n ≤ len-at_) :
    at_.toNat + n.toNat ≤ len.toNat := by
  change n.toNat ≤ (len-at_).toNat at fits
  rw [BitVec.toNat_sub_of_le cursor] at fits
  have h : at_.toNat ≤ len.toNat := cursor
  omega

/-- Word writes at 23 and 31, optional bzero, an unshifted schema, and a
positive payload copy/checksum all fall in their live byte loans. -/
theorem frame (base cap start n srcLen : Nat) (live : base+cap < 2^64)
    (header : 40 ≤ start) (fits : start+n ≤ cap) (reads : n ≤ srcLen) :
    23+8 ≤ cap ∧ 31+8 ≤ cap ∧ 40+(start-40) ≤ cap ∧
    base+start+n < 2^64 ∧ ∀ i, i<n → i<srcLen ∧ start+i<cap := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro i inside
  constructor <;> omega

/-- In-place sealing and opening compute the payload length by subtracting a
checked start from an exact, in-bounds used length. -/
theorem inplace (used start cap : W) (cursor : start ≤ used) (fits : used ≤ cap) :
    start.toNat + (used-start).toNat = used.toNat ∧
    start.toNat + (used-start).toNat ≤ cap.toNat := by
  rw [BitVec.toNat_sub_of_le cursor]
  have h : start.toNat ≤ used.toNat := cursor
  have k : used.toNat ≤ cap.toNat := fits
  omega

/-- The machine's three unsigned capacity guards imply the copy ranges, both
delimiters, the four-digit suffix, the checksum span and exact nonwrapping
successful length. The same length checks precede either UTF-8 cache lookup. -/
theorem literal (cap tag body : W) (overhead : (6:W) ≤ cap) (first : tag ≤ cap-6)
    (second : body ≤ (cap-6)-tag) :
    tag.toNat+1+body.toNat+5 ≤ cap.toNat ∧
    (∀ i, i<tag.toNat → i<cap.toNat) ∧
    (∀ i, i<body.toNat → tag.toNat+1+i<cap.toNat) ∧
    (∀ i, i<4 → tag.toNat+1+body.toNat+1+i<cap.toNat) := by
  have a : 6+tag.toNat ≤ cap.toNat := room 6 tag cap overhead first
  have b := room tag body (cap-6) first second
  rw [BitVec.toNat_sub_of_le overhead] at b
  change tag.toNat+body.toNat ≤ cap.toNat-6 at b
  refine ⟨by omega, ?_, ?_, ?_⟩
  all_goals
    intro i inside
    omega

/-- The reader's two guards make the colon, tag comparisons, UTF-8 end
offset, checksum and four suffix reads valid, including zero-length tags. -/
theorem parse (cap tag : W) (fixed : (7:W) ≤ cap) (fits : tag ≤ cap-7) :
    tag.toNat < cap.toNat ∧ tag.toNat+1 ≤ cap.toNat-5 ∧
    (∀ i, i<4 → cap.toNat-5+1+i < cap.toNat) := by
  have h : 7+tag.toNat ≤ cap.toNat := room 7 tag cap fixed fits
  refine ⟨by omega, by omega, ?_⟩
  intro i inside
  omega

open Lean in
run_cmd do
  for name in [``room,``frame,``inplace,``literal,``parse] do
    for ax in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected frame call-domain assumption {ax}"

end Norito.FrameCalls
