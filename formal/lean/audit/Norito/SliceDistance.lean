import Lean

/-! AArch64 copy dispatch compares the unsigned absolute pointer distance to
the copy length. This fact follows from the full disjoint slice loan for every
in-bounds subrange, and includes empty slices at arbitrary addresses. -/
namespace Norito.SliceDistance
abbrev W := BitVec 64

theorem distance (out cap src len off size : W)
    (validOut : out.toNat + cap.toNat < 2^64) (_validSrc : src.toNat + len.toNat < 2^64)
    (separate : cap.toNat = 0 ∨ len.toNat = 0 ∨
      out.toNat + cap.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ out.toNat)
    (cursor : off ≤ cap) (fit : size ≤ cap - off) (reads : size ≤ len) :
    let dest := out + off
    size ≤ (if src ≤ dest ∧ dest-src ≠ 0 then dest-src else src-dest) := by
  dsimp only
  have ho : off.toNat ≤ cap.toNat := cursor
  have hs : size.toNat ≤ (cap-off).toNat := fit
  rw [BitVec.toNat_sub_of_le cursor] at hs
  have hr : size.toNat ≤ len.toNat := reads
  have hd : (out+off).toNat = out.toNat + off.toNat := BitVec.toNat_add_of_lt (by omega)
  by_cases zero : size.toNat = 0
  · change size.toNat ≤ _
    omega
  split
  next h =>
    change size.toNat ≤ ((out+off)-src).toNat
    rw [BitVec.toNat_sub_of_le h.1, hd]
    have hge : src.toNat ≤ (out+off).toNat := h.1
    omega
  next h =>
    have hle : (out+off) ≤ src := by
      change (out+off).toNat ≤ src.toNat
      by_cases lt : src.toNat < (out+off).toNat
      · exfalso
        have ge : src ≤ out+off := by change src.toNat ≤ (out+off).toNat; omega
        apply h
        refine ⟨ge,?_⟩
        intro eq
        have k := congrArg BitVec.toNat eq
        rw [BitVec.toNat_sub_of_le ge] at k
        change (out+off).toNat - src.toNat = 0 at k
        omega
      · omega
    change size.toNat ≤ (src-(out+off)).toNat
    rw [BitVec.toNat_sub_of_le hle, hd]
    have kle : (out+off).toNat ≤ src.toNat := hle
    omega
/-- Equivalent premises in the unsigned word language used by the ARM64
translation. The emitted query may use this local theorem to discharge the
compiler's pointer-distance dispatch. -/
theorem word_distance (out cap src len off size : W) :
    out ≤ 0xffffffffffffffff-cap → src ≤ 0xffffffffffffffff-len →
    (cap = 0 ∨ len = 0 ∨ out+cap ≤ src ∨ src+len ≤ out) →
    off ≤ cap → size ≤ cap-off → size ≤ len →
    size ≤ (if src ≤ out+off ∧ (out+off)-src ≠ 0 then (out+off)-src else src-(out+off)) := by
  intro ho hs disjoint cursor fit reads
  have nowrap (x l : W) (h : x ≤ 0xffffffffffffffff-l) : x.toNat+l.toNat < 2^64 := by
    change x.toNat ≤ ((0xffffffffffffffff : W)-l).toNat at h
    have bound : l ≤ (0xffffffffffffffff : W) := by
      change l.toNat ≤ 18446744073709551615
      have lt := l.isLt
      omega
    rw [BitVec.toNat_sub_of_le bound] at h
    change x.toNat ≤ 18446744073709551615-l.toNat at h
    have lt := l.isLt
    omega
  apply distance _ _ _ _ _ _ (nowrap _ _ ho) (nowrap _ _ hs) _ cursor fit reads
  rcases disjoint with a|b|c|d
  · exact Or.inl (by simp [a])
  · exact Or.inr (Or.inl (by simp [b]))
  · exact Or.inr (Or.inr (Or.inl (by
      change (out+cap).toNat ≤ src.toNat at c
      rwa [BitVec.toNat_add_of_lt (nowrap _ _ ho)] at c)))
  · exact Or.inr (Or.inr (Or.inr (by
      change (src+len).toNat ≤ out.toNat at d
      rwa [BitVec.toNat_add_of_lt (nowrap _ _ hs)] at d)))

open Lean in
run_cmd do
  for ax in ← collectAxioms ``word_distance do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected slice-distance assumption {ax}"
end Norito.SliceDistance
