import Lean

/- The executable scale and scale_wide in the RS16 trial use checked
   machine operations. This separate integer model relates their guards
   to the ordinary product. It assumes the operand domains, the equations
   in the Makoto contracts and the machine word width. -/
namespace Rs16Geometry

def limit : Int := 18446744073709551615

def limbProduct (wide limb : Int) : Int :=
  let high := wide / 4294967296
  let low := wide % 4294967296
  let weight := high * limb
  let upper := weight * 4294967296
  let lower := low * limb
  if high > 4294967295 ∨ low > 4294967295 ∨ weight > 4294967295 ∨ lower > limit - upper
    then -1 else upper + lower

def scaled (a b : Int) : Int :=
  if a ≤ 4294967295 then
    if b ≤ 4294967295 then a * b else limbProduct b a
  else if b > 4294967295 then -1 else limbProduct a b

theorem limb_exact {wide limb : Int}
    (hw : 0 ≤ wide ∧ wide ≤ limit) (hl : 0 ≤ limb ∧ limb ≤ 4294967295) :
    limbProduct wide limb = if wide * limb ≤ limit then wide * limb else -1 := by
  have decomp : wide * limb =
      (wide / 4294967296 * limb) * 4294967296 + wide % 4294967296 * limb := by
    calc
      _ = (wide / 4294967296 * 4294967296 + wide % 4294967296) * limb :=
        congrArg (· * limb) (Int.ediv_mul_add_emod wide 4294967296).symm
      _ = _ := by rw [Int.add_mul, Int.mul_right_comm (wide / 4294967296)]
  have lower := Int.mul_nonneg (show 0 ≤ wide % 4294967296 by omega) hl.1
  unfold limbProduct limit
  unfold limit at hw
  dsimp only
  split <;> split <;> omega

theorem scale_exact {a b : Int} (ha : 0 ≤ a ∧ a ≤ limit) (hb : 0 ≤ b ∧ b ≤ limit) :
    scaled a b = if a * b ≤ limit then a * b else -1 := by
  unfold scaled
  split
  next smallA =>
    split
    next smallB =>
      have h := Int.mul_le_mul smallA smallB hb.1 (by decide)
      exact (if_pos (show a * b ≤ limit by unfold limit; omega)).symm
    next =>
      rw [limb_exact hb ⟨ha.1, smallA⟩, Int.mul_comm b a]
  next largeA =>
    split
    next largeB =>
      have h := Int.mul_le_mul (show 4294967296 ≤ a by omega)
        (show 4294967296 ≤ b by omega) (by decide) ha.1
      exact (if_neg (show ¬a * b ≤ limit by unfold limit; omega)).symm
    next smallB =>
      exact limb_exact ha ⟨hb.1, by omega⟩

-- The stripe capacity check originally used division by k. The computed
-- product is now the overflow test, including at the maximum word.
theorem capacity_check {k row : Int} (hk : 0 < k ∧ k ≤ limit) (hr : 0 < row ∧ row ≤ limit) :
    scaled k row > 0 ↔ row ≤ limit / k := by
  rw [scale_exact ⟨Int.le_of_lt hk.1, hk.2⟩ ⟨Int.le_of_lt hr.1, hr.2⟩,
      Int.le_ediv_iff_mul_le hk.1, Int.mul_comm row k]
  have pos := Int.mul_pos hk.1 hr.1
  split <;> omega

-- The earlier code computed the last row from the payload minus the
-- complete stripes. The index of the final byte gives the same residue.
theorem terminal_index (payload capacity k : Int) :
    let earlier := (payload - 1) / capacity
    2 * (1 + (payload - earlier * capacity - 1) / (2 * k)) =
      2 * (((payload - 1) % capacity) / (2 * k) + 1) := by
  have h := Int.ediv_mul_add_emod (payload - 1) capacity
  have e : payload - (payload - 1) / capacity * capacity - 1 = (payload - 1) % capacity := by omega
  dsimp only
  rw [e, Int.add_comm 1]

theorem word_division {n : Int} (hn : 0 ≤ n) (d : Int) :
    n.tdiv d = n / d ∧ n.tmod d = n % d := by
  simp [Int.tdiv_eq_ediv, Int.tmod_eq_emod, hn]

-- The validated row count already rules out overflow of the workspace
-- product tested in the original shape function.
theorem workspace_bound {k m : Int} (hk : 0 < k) (hm : 0 < m) (sum : k + m ≤ 65535) :
    k ≤ limit / (m + 3) := by
  apply (Int.le_ediv_iff_mul_le (show 0 < m + 3 by omega)).mpr
  have h := Int.mul_le_mul (show k ≤ 65535 by omega) (show m + 3 ≤ 65538 by omega)
    (by omega) (by decide)
  unfold limit
  omega

theorem terminal_bound {payload capacity k : Int}
    (hp : 0 < payload) (hc : 0 < capacity ∧ capacity ≤ limit)
    (even : capacity % 2 = 0) (hk : 0 < k) :
    (payload - 1) / capacity < payload ∧
    (payload - 1) % capacity / (2 * k) < 9223372036854775807 := by
  have stripe := Int.mul_le_mul_of_nonneg_left (show 1 ≤ capacity by omega) (Int.le_of_lt hp)
  have rem := Int.emod_lt_of_pos (payload - 1) hc.1
  unfold limit at hc
  constructor
  · apply (Int.ediv_lt_iff_lt_mul hc.1).mpr
    omega
  · apply (Int.ediv_lt_iff_lt_mul (show 0 < 2 * k by omega)).mpr
    omega

theorem even_capacity {k row : Int} (hr : row % 2 = 0) : (k * row) % 2 = 0 := by
  rw [Int.mul_emod, hr]
  simp

-- The checked implementation obtains a word-sized width sum before scaling
-- by the row count. This guard cannot reject a representable encoding.
theorem fit_widths {full width last rows : Int} (hf : 0 ≤ full)
    (hw : 2 ≤ width) (hl : 2 ≤ last) (hn : 0 < rows)
    (fits : (full * width + last) * rows ≤ limit) :
    full * width + last ≤ limit ∧ (full + 1) * rows ≤ limit := by
  have area := Int.mul_le_mul_of_nonneg_left hw hf
  have pos : 0 ≤ full * width + last := by omega
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ rows by omega) pos
  have h' := Int.mul_le_mul_of_nonneg_right (show full + 1 ≤ full * width + last by omega)
    (Int.le_of_lt hn)
  omega

-- For a stripe prefix of length full followed by a single terminal stripe,
-- the last byte of a row always precedes the end of the encoded buffer.
-- The checked base and offset products therefore both fit in one word.
theorem chunk_bounds {full rows width last index : Int}
    (hr : 0 < rows) (hw : 0 < width) (hl : 0 < last)
    (hi : 0 ≤ index ∧ index < (full + 1) * rows)
    (fits : (full * width + last) * rows ≤ limit) :
    let stripe := index / rows
    let size := if stripe = full then last else width
    let base := stripe * rows * width
    let offset := index % rows * size
    0 ≤ base ∧ 0 ≤ offset ∧ 0 < size ∧
      base + offset + size ≤ (full * width + last) * rows ∧
      base ≤ limit ∧ offset ≤ limit := by
  let stripe := index / rows
  let size := if stripe = full then last else width
  have sr : 0 ≤ stripe := Int.ediv_nonneg hi.1 (Int.le_of_lt hr)
  have bound : stripe < full + 1 := (Int.ediv_lt_iff_lt_mul hr).mpr hi.2
  have hs : 0 < size := by unfold size; split <;> assumption
  have hb := Int.mul_nonneg (Int.mul_nonneg sr (Int.le_of_lt hr)) (Int.le_of_lt hw)
  have ho := Int.mul_nonneg (Int.emod_nonneg index (Int.ne_of_gt hr)) (Int.le_of_lt hs)
  have stripe_end : stripe * width + size ≤ full * width + last := by
    unfold size
    split
    next eq => simp [eq]
    next ne =>
      have h := Int.mul_le_mul_of_nonneg_right (show stripe + 1 ≤ full by omega)
        (Int.le_of_lt hw)
      rw [Int.add_mul, Int.one_mul] at h
      omega
  have rem := Int.emod_lt_of_pos index hr
  have tail := Int.mul_le_mul_of_nonneg_right (show index % rows + 1 ≤ rows by omega)
    (Int.le_of_lt hs)
  rw [Int.add_mul, Int.one_mul, Int.mul_comm rows size] at tail
  have total := Int.mul_le_mul_of_nonneg_right stripe_end (Int.le_of_lt hr)
  rw [Int.add_mul, Int.mul_right_comm stripe width rows] at total
  change 0 ≤ stripe * rows * width ∧ 0 ≤ index % rows * size ∧ 0 < size ∧
      stripe * rows * width + index % rows * size + size ≤ (full * width + last) * rows ∧
      stripe * rows * width ≤ limit ∧ index % rows * size ≤ limit
  omega

-- Doubling in the polynomial basis. The left side is the old 32-bit
-- shift and reduction. The right side reduces the low 16 bits after
-- removing the leading term of the polynomial.
theorem double_equiv (x : BitVec 16) :
    let shifted := x.zeroExtend 32 <<< 1
    let twice := 2 * x.zeroExtend 32
    (if shifted ≥ 65536 then (shifted ^^^ 0x1100b).truncate 16 else shifted.truncate 16) =
      (if twice ≥ 65536 then (twice - 65536).truncate 16 ^^^ 0x100b else twice.truncate 16) := by
  bv_decide

end Rs16Geometry
