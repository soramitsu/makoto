import Makoto.V2

/-! Frame rule for the fixed-width host operations. The status does not
    restrict changes inside the write window on a failed request. -/
namespace Makoto.S1.Prefix
set_option autoImplicit false

def fits (xs : List Int) (n : Int) : Prop :=
  (0 : Int) ≤ 0 ∧ 0 ≤ n ∧ n ≤ Seq.len xs

variable {xs ys w : List Int} {n z : Int}

theorem small (same : Seq.len ys = Seq.len xs)
    (fallback : ¬fits xs n → ys = xs ∧ z < 0)
    (short : Seq.len ys < n) : ys = xs ∧ z < 0 := by
  apply fallback
  intro h
  have le := h.2.2
  omega

theorem unchanged (nonneg : 0 ≤ n) (same : Seq.len ys = Seq.len xs)
    (width : fits xs n → Seq.len w = n - 0)
    (set : fits xs n → ys = V2.list_splice xs 0 n w)
    (room : n ≤ Seq.len ys) (i : Int) (after : n ≤ i) :
    Seq.get ys i = Seq.get xs i := by
  have ok : fits xs n := ⟨by omega, nonneg, by omega⟩
  have len := width ok
  simp only [Seq.len] at len
  have ge : w.length ≤ i.toNat := by omega
  have eq : n.toNat + (i.toNat - w.length) = i.toNat := by omega
  rw [set ok]
  simp only [Seq.get, if_pos (show 0 ≤ i by omega), V2.list_splice, Int.toNat_zero,
    List.take_zero, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right ge, List.getElem?_drop, eq]

theorem fixed (status : (-4095 ≤ z ∧ z ≤ -1) ∨ z = n) :
    (-4095 ≤ z ∧ z < 0) ∨ z = n := by omega

theorem shortFailure :
    Seq.len ([7,7] : List Int) < 3 ∧ ¬fits [7,7] 3 := by unfold fits Seq.len; decide +kernel

theorem changedPrefix :
    V2.list_splice [7,7,7] 0 2 [1,2] = ([1,2,7] : List Int) := by rfl

end Makoto.S1.Prefix
