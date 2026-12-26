import Makoto.V2

/-! Bounds at the two reads in gate's main::draw. The hypotheses are
    numbered from zero in the original Ukehi rows. For h2 the caller
    projects the length equality from the array's shape. -/
namespace Makoto.S1.GateBounds
set_option autoImplicit false

/-- The first read uses the slice returned by the random operation. -/
theorem s6Kernel (v1 v3 v5 : List Int)
    (h2 : Seq.len v1 = 1)
    (h6 : Seq.len v3 = Seq.len v1)
    (h12 : v5 = v3) :
    0 < Seq.len v5 := by
  rw [h12,h6,h2]
  decide

/-- At loop exit the selected array is either the original one or the
    one written by the operation. The length facts for the write apply
    only on the second edge. -/
theorem s13Kernel (v1 v3 v5 : List Int) (v16 : Int) (v17 : List Int)
    (h2 : Seq.len v1 = 1)
    (h3 : v16 = 0 ∨ v16 = 1)
    (h8 : v16 = 1 → Seq.len v3 = Seq.len v1)
    (h14 : v16 = 1 → v5 = v3)
    (h32 : v16 = 0 → v17 = v1)
    (h33 : v16 = 1 → v17 = v5) :
    0 < Seq.len v17 := by
  cases h3 with
  | inl edge =>
    rw [h32 edge,h2]
    decide
  | inr edge =>
    rw [h33 edge]
    exact s6Kernel v1 v3 v5 h2 (h8 edge) (h14 edge)

#print axioms s6Kernel
#print axioms s13Kernel
end Makoto.S1.GateBounds
