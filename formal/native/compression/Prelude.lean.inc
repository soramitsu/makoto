import Lean
import Std.Tactic.BVDecide
theorem shaChoice {w} (a b c : BitVec w) : (a &&& b) ||| (c &&& (~~~a)) = (a &&& b) ^^^ ((~~~a) &&& c) := by
  ext i hi; simp [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]; cases a[i] <;> simp
theorem shaMajor {w} (a b c : BitVec w) : ((b ^^^ c) &&& a) ^^^ (b &&& c) = ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c) := by
  ext i hi; simp [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> simp
theorem shaMajorR {w} (a b c : BitVec w) : (a &&& (b ^^^ c)) ^^^ (b &&& c) = ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c) := by
  rw [BitVec.and_comm a (b ^^^ c), shaMajor]
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
