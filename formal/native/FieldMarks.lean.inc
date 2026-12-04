import Makoto.NativeLoops
open Makoto.NativeLoops.Suffix

-- This is the decreasing position loop in the signed finish_field. At each
-- iteration read/write at the highest remaining index first.
def backwards (m : Nat → UInt8) (s d : Nat) : Nat → Nat → UInt8
  | 0 => m
  | n+1 => backwards (put m (d+n) (m (s+n))) s d n

theorem backwards_is_memmove (m : Nat → UInt8) (s d n : Nat) (up : s ≤ d) :
    backwards m s d n = move m s d n := by
  induction n generalizing m with
  | zero => funext i; simp [backwards,move]; omega
  | succ n ih =>
    rw [backwards,ih]
    funext i
    simp only [move,put]
    repeat' split
    all_goals first | rfl | (exfalso;omega) | (congr 1 <;> omega)

theorem reservation_bounds (pos lim : Nat) (hw : lim<2^64) (layoutFixed : Bool) :
    let width := if layoutFixed then 8 else 1
    (if layoutFixed then pos≤lim ∧ 8≤lim-pos else pos<lim) ↔
      pos+width ≤ lim ∧ pos+width < 2^64 := by
  cases layoutFixed <;> simp <;> omega

-- Width and the lower bound on the size in each multi-byte u64 class are
-- proved by the complete, actual-prefix width class certificate.
theorem overlapping_backpatch (base pos child limit reserved width : Nat)
    (before : pos+reserved ≤ child) (endFits : child ≤ limit)
    (nonwrap : base+limit < 2^64) (wide : reserved < width ∧ width ≤ 10)
    (sizeClass : 128 ≤ child-(pos+reserved))
    (after : width-reserved ≤ limit-child) :
    let size := child-(pos+reserved)
    let extra := width-reserved
    let src := base+pos+reserved
    let dst := src+extra
    0<extra ∧ 0<size ∧ child≤limit-extra ∧ src<dst ∧ dst-src<size ∧
      pos+width ≤ limit ∧ dst+size ≤ base+limit ∧ child+extra<2^64 := by
  dsimp; omega

def fields (sealing compact failed mark matched ok : Bool) : Nat :=
  let call := !failed && matched
  let f := failed || (!sealing && (!matched || !ok))
  let m := mark || (!sealing && call && ok && compact)
  call.toNat + 2*f.toNat + 4*m.toNat
