import AcquireTypes

/-!
Only the acquired prefix needs allocator guarantees. An empty slot has
no payload and uses its element width as the dangling address. Fresh
allocations start above both dangling addresses. The final loop uses
a smaller stack window than the nested allocation calls.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

structure Contract (x : Regs) (n k : Nat) (b : Bases) : Prop where
  count : k ≤ 8
  positive : 0 < k → 0 < n
  base : ∀ c, c < k → 16 ≤ (b c).toNat
  fits : ∀ c, c < k → (b c).toNat + n * width c < 2^64
  aligned : ∀ c, c < k → (b c).toNat % width c = 0
  stack : ∀ c, c < k → (b c).toNat + n * width c ≤ (x 31).toNat - 1200 ∨
    (x 31).toNat ≤ (b c).toNat
  apart : ∀ c, c < k → ∀ d, d < k → c ≠ d →
    (Region.mk (b c) (n * width c)).separate (Region.mk (b d) (n * width d))

variable {x : Regs} {n k c : Nat} {b : Bases} {m : Memory}

private theorem dangling (c : Nat) : (BitVec.ofNat 64 (width c)).toNat = width c := by
  rw [BitVec.toNat_ofNat]
  have := widths c
  exact Nat.mod_eq_of_lt (by omega)

private theorem acquired (hc : c < k) :
    allocation (vectors n k b m) (pointers b k) c = ⟨b c,n * width c⟩ := by
  simp [allocation,pointers,vectors,hc,width]

private theorem vacant (hc : ¬c < k) :
    allocation (vectors n k b m) (pointers b k) c = ⟨BitVec.ofNat 64 (width c),0⟩ := by
  simp [allocation,pointers,vectors,hc]

theorem Contract.space (h : Contract x n k b) (m : Memory) :
    Allocated (vectors n k b m) (pointers b k) := by
  constructor
  · intro c _
    by_cases hc : c < k
    · rw [acquired hc]
      exact h.fits c hc
    · rw [vacant hc]
      exact (BitVec.ofNat 64 (width c)).isLt
  · intro c _
    change (pointers b k c).toNat % width c = 0
    by_cases hc : c < k
    · rw [pointers,if_pos hc]
      exact h.aligned c hc
    · rw [pointers,if_neg hc,dangling,Nat.mod_self]
  · intro c _ d _ ne
    have wc := widths c
    have wd := widths d
    by_cases hc : c < k <;> by_cases hd : d < k
    · rw [acquired hc,acquired hd]
      exact h.apart c hc d hd ne
    · rw [acquired hc,vacant hd]
      right
      change (BitVec.ofNat 64 (width d)).toNat + 0 ≤ (b c).toNat
      rw [dangling]
      have := h.base c hc
      omega
    · rw [vacant hc,acquired hd]
      left
      change (BitVec.ofNat 64 (width c)).toNat + 0 ≤ (b d).toNat
      rw [dangling]
      have := h.base d hd
      omega
    · rw [vacant hc,vacant hd]
      exact Nat.le_total _ _

theorem Contract.away (h : Contract x n k b) (m : Memory) (room : 1200 ≤ (x 31).toNat)
    (c : Nat) (_hc : c < 8) :
    (allocation (vectors n k b m) (pointers b k) c).stop ≤ (x 31).toNat - 1072 ∨
      (x 31).toNat ≤ (pointers b k c).toNat := by
  by_cases active : c < k
  · rw [acquired active,pointers,if_pos active]
    exact (h.stack c active).imp_left (fun bound => Nat.le_trans bound (by omega))
  · left
    rw [vacant active]
    change (BitVec.ofNat 64 (width c)).toNat + 0 ≤ _
    rw [dangling]
    have := widths c
    omega

theorem Contract.nonnull (h : Contract x n k b) (c : Nat) : pointers b k c ≠ 0 := by
  intro zero
  have bad : (pointers b k c).toNat = 0 := congrArg BitVec.toNat zero
  by_cases active : c < k
  · rw [pointers,if_pos active] at bad
    have := h.base c active
    omega
  · rw [pointers,if_neg active,dangling] at bad
    have := widths c
    omega

/-- The backing memory may include undefined bytes. A vacant slot
contributes no addresses to the correspondence. -/
theorem mirrors (n k : Nat) (b : Bases) (m : Memory) :
    Pusher.Mirrors m (vectors n k b m) (pointers b k) := by
  intro c _ q hit
  by_cases active : c < k
  · rw [acquired active] at hit
    have lo : (b c).toNat ≤ q.toNat := hit.1
    have addr : offset (b c) (q.toNat - (b c).toNat) = q := by
      apply BitVec.eq_of_toNat_eq
      exact (Bytes.offsetExact (by have := q.isLt; omega)).trans (Nat.add_sub_of_le lo)
    simp only [pointers,vectors,if_pos active,addr]
  · rw [vacant active] at hit
    exact (Nat.not_lt_of_ge hit.1 hit.2).elim

#print axioms Contract.space
#print axioms Contract.away
#print axioms Contract.nonnull
#print axioms mirrors
end NiuePay.A64.Deferred.Capture.Projection.Acquire
