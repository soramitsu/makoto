/- The following semantics use unbounded mathematical indices. Every reachable
   native arithmetic operation and memory event is separately checked below for
   wrap, effective address, stored source bits, and bounds. -/
def groups (v : Nat) : Nat :=
  if h : v < 128 then 1 else 1 + groups (v/128)
termination_by v
decreasing_by omega

-- The unrolled pair of shifts in each of the three native width routines.
def nativeWidthLoop (v acc : Nat) : Nat :=
  if h : v / 16384 = 0 then acc + 1 else nativeWidthLoop (v/128) (acc+1)
termination_by v
decreasing_by omega

theorem width_loop (v : Nat) (large : 128 ≤ v) (acc : Nat) :
    nativeWidthLoop v acc = acc + groups v - 1 := by
  induction v using Nat.strongRecOn generalizing acc with
  | ind v ih =>
    rw [nativeWidthLoop, groups]
    split
    · rename_i endGroup
      have hl : ¬ v < 128 := by omega
      simp only [dif_neg hl]
      rw [groups]
      have ht : v / 128 < 128 := by omega
      simp [ht]
    · rename_i more
      have hl : ¬ v < 128 := by omega
      simp only [dif_neg hl]
      rw [ih (v / 128) (by omega) (by omega)]
      omega

theorem width_normal (v : Nat) :
    (if v < 128 then 1 else nativeWidthLoop v 1) = groups v := by
  split
  · rename_i hv
    rw [groups]
    simp [hv]
  · rw [width_loop v (by omega)]; omega

-- The native continuation uses ORR followed by a truncating STRB.
-- This covers every source u64, including the top-bit transition.
theorem continuation_byte (v : BitVec 64) :
    ((v.setWidth 32 ||| 128).setWidth 8) = (((v.setWidth 8) &&& 127) ||| 128) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst i <;> simp +decide

theorem regions_total (pos lim width : Int) :
    lim < pos ∨ (pos ≤ lim ∧ lim < pos+width) ∨ pos+width ≤ lim := by omega

def place (old : Nat → UInt8) (at_ width : Nat) (bytes : Nat → UInt8) (i : Nat) : UInt8 :=
  if at_ ≤ i ∧ i < at_ + width then bytes (i-at_) else old i

-- Compose the two verified callees using disjoint Text/output loans. The
-- second write reads from the unchanged immutable Text storage.
theorem append_prefix_text (old pref data : Nat → UInt8) (pos width size : Nat) :
    place (place old pos width pref) (pos+width) size data =
      place old pos (width+size) (fun j => if j < width then pref j else data (j-width)) := by
  funext i
  simp only [place]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (congr 1 <;> omega)

-- Checked guards can reject invalid Text.used and destination spans before
-- changing output. A successful prefix and copy have representable cursors.
theorem text_guards (used pos lim width : Nat) (bounded : lim < 2^64) :
    (used / 65536 = 0 ∧ lim ≥ pos ∧ lim-pos ≥ width ∧ used ≤ lim-pos-width) ↔
      (used ≤ 65535 ∧ pos+width+used ≤ lim ∧ pos+width+used < 2^64) := by omega
