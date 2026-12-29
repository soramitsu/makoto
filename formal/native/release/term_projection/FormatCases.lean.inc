import audit.Norito.SliceDistance
import Std.Tactic.BVDecide
import Lean
namespace @ns@
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000
abbrev W := BitVec 64
theorem copyDecision (out cap src len off : W) (outOK : out ≤ 0xffffffffffffffff-cap)
    (srcOK : src ≤ 0xffffffffffffffff-len)
    (disjoint : cap=0 ∨ len=0 ∨ out+cap ≤ src ∨ src+len ≤ out)
    (offset : off ≤ cap) (fit : len ≤ cap-off) (positive : len ≠ 0) :
    src ≠ out+off ∧ len ≤ (if src ≤ out+off ∧ (out+off)-src ≠ 0 then (out+off)-src else src-(out+off)) := by
  have distance := Norito.SliceDistance.word_distance out cap src len off len outOK srcOK disjoint offset fit (by exact BitVec.le_refl _)
  refine ⟨?_,distance⟩; intro same; rw [← same] at distance; simp at distance; exact positive distance
def valid @binders@ : Bool :=
@domain@
@declarations@@capacity@
theorem arithmetic @binders@ (ok : utf1 ≤ 1 ∧ utf2 ≤ 1) :
  @abstract@ := by
@partition@
@restore@theorem partition @binders@ (ok : valid @args@ = true) :
  @alternatives@ := by
  have bools : utf1 ≤ 1 ∧ utf2 ≤ 1 := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok; grind
  rcases arithmetic @args@ bools with h | h | h | h | h | h | h | h | h
@witnesses@namespace Audit
@audit@
run_cmd checkCoreAxioms `@ns@.partition false
end Audit
end @ns@
