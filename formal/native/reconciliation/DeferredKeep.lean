import DeferredView

/-!
Transport the actual vector headers and backing bytes across calls.
The caller may change any byte in its 480-byte private stack region,
including the assertion slots and both lower frames.
-/
namespace NiuePay.A64.Deferred.Keep
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureMemory (Header vectorArea)
set_option maxHeartbeats 800000

variable {x : Regs} {cols : Word} {b : Bases} {n : Lengths} {m post : Memory}
    {rows : List Row}

private theorem stable {r : Region} {q : Word}
    (same : ∀ w, ¬(View480.space x).contains w → post w = m w)
    (away : r.separate (View480.space x)) (inside : r.contains q) : post q = m q := by
  apply same
  unfold Region.contains at inside ⊢
  unfold Region.separate at away
  omega

theorem header (p : View480.Private x cols b n)
    (same : ∀ q, ¬(View480.space x).contains q → post q = m q)
    (h : Header m cols b n) : Header post cols b n := by
  have unchanged : ∀ j, j < 192 → post (offset cols j) = m (offset cols j) := by
    intro j hj
    apply stable same p.vectors
    have fits : cols.toNat + 192 ≤ 2^64 := h.fit
    have pos : (offset cols j).toNat = cols.toNat + j := Bytes.offsetExact (by omega)
    change cols.toNat ≤ _ ∧ _ < cols.toNat + 192
    omega
  refine ⟨h.fit, h.aligned, ?_, ?_⟩
  · intro c hc i hi
    rw [unchanged _ (by omega), h.data c hc i hi]
  · intro c v hv i hi
    have bound : c < 8 := by
      apply Classical.byContradiction
      intro large
      have no : lengthAt n c = none := by
        have : c = 8 + (c - 8) := by omega
        rw [this, Nat.add_comm]
        rfl
      rw [no] at hv
      contradiction
    rw [unchanged _ (by omega), h.sizes c v hv i hi]

theorem backing (p : View480.Private x cols b n)
    (same : ∀ q, ¬(View480.space x).contains q → post q = m q)
    (source : Backing m b n rows) : Backing post b n rows := by
  refine ⟨source.size, source.fits, source.aligned, ?_⟩
  intro j r found c hc i hi
  rw [← source.initialized j r found c hc i hi]
  apply stable same (p.columns c hc)
  have bound := (List.getElem?_eq_some_iff.mp found).1
  rw [source.size] at bound
  have size := Nat.mul_le_mul_right (stride (ColumnMemory.wide c))
    (show j + 1 ≤ n.kind.toNat from bound)
  rw [Nat.succ_mul] at size
  have fit := source.fits c hc
  simp only [Region.contains, Region.stop, column, BitVec.toNat_ofNat] at fit ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms header
#print axioms backing
end NiuePay.A64.Deferred.Keep
