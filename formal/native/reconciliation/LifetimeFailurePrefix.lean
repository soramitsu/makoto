import LifetimeMemory
import LifetimeFailureStores

/-!
At the allocation failure cut the heap belongs to the first k columns.
Relate the live header bytes in scratch space to the exact prefix,
including the failure of the first reservation. The failed column and
the remaining zero-capacity headers contribute no addresses.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

structure Partial (y : Regs) (m : Memory) (v : Vectors) (b : Bases) (k : Nat) : Prop where
  room : 32 ≤ (y 31).toNat
  fit : (y 31).toNat + 768 ≤ 2^64
  dst : y 0 = Bridge.receipt (offset (y 31) 288)
  space : Allocated v b
  live : Pusher.LiveHeaders m (offset (y 31) 8) v b
  count : k < 8
  acquired : ∀ c, c < 8 → ((v c).cap ≠ 0 ↔ c < k)

def enter (y : Regs) (lr : Word) : Regs := fun i =>
  if i = 0 then offset (y 31) 8 else if i = 8 then -1 else if i = 30 then lr else y i

variable {y : Regs} {m : Memory} {v : Vectors} {b : Bases} {k : Nat}

theorem held (h : Partial y m v b k) : owned v b = (List.range k).map b := by
  have masks : ∀ n : Fin 8,
      (List.range 8).filter (fun i => decide (i < n.val)) = List.range n.val := by decide
  have cut : (List.range 8).filter (fun i => decide (i < k)) = List.range k :=
    masks ⟨k,h.count⟩
  unfold owned owners
  congr 1
  refine Eq.trans ?_ cut
  apply List.filter_congr
  intro i hi
  simp only [h.acquired i (List.mem_range.mp hi)]

theorem position (h : Partial y m v b k) {i : Nat} (hi : i < 768) :
    (offset (y 31) i).toNat = (y 31).toNat + i := by
  have fit := h.fit
  exact Bytes.offsetExact (by omega)

theorem prepared (h : Partial y m v b k) (lo hi lr : Word) :
    Input (enter y lr) (mark (y 31) lo hi m) v b := by
  refine ⟨h.room,h.space,?_,?_⟩
  · change (y 31).toNat ≤ (offset (y 31) 8).toNat ∧
      (offset (y 31) 8).toNat + 192 ≤ (y 31).toNat + 768
    rw [position h (by decide)]
    omega
  · apply Bridge.kept h.live
    intro q hit
    change (offset (y 31) 8).toNat ≤ q.toNat ∧ q.toNat < (offset (y 31) 8).toNat + 192 at hit
    rw [position h (by decide)] at hit
    exact outside h.fit lo hi m q (.inl (by omega))

/-- Transfer any complete word inside the live window to the returned
state. The caller uses this both for the scratch saves and the error. -/
theorem word (h : Partial y m v b k) {a z : Memory} (same : Same (y 31) a z)
    {i : Nat} (bound : i + 8 ≤ 768) :
    read64 z (offset (y 31) i) = read64 a (offset (y 31) i) := by
  have byte (j : Nat) (hj : j < 8) :
      z (offset (offset (y 31) i) j) = a (offset (offset (y 31) i) j) := by
    rw [show offset (offset (y 31) i) j = offset (y 31) (i+j) by
      simp [offset,BitVec.add_assoc,BitVec.ofNat_add]]
    apply same <;> rw [position h (by omega)] <;> omega
  simp only [read64,byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide),
    byte 4 (by decide),byte 5 (by decide),byte 6 (by decide),byte 7 (by decide)]

#print axioms held
#print axioms position
#print axioms prepared
#print axioms word
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
