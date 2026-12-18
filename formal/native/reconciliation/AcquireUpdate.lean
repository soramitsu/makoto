import AcquireSlots

/-!
Only the current slot is modified. The remaining length and capacity
reads come from memory after all earlier acquisitions.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def insert (b : Bases) (c : Nat) (a : Word) : Bases :=
  fun i => if i = c then a else b i

variable {p q : Word} {m z : Memory} {n k c : Nat} {b : Bases}

theorem Grid.next (h : Grid m p n k b) (fit : p.toNat + 192 ≤ 2^64)
    (hk : k < 8) (a : Word) :
    Grid (commit m p k (BitVec.ofNat 64 n) a) p n (k+1) (insert b k a) := by
  intro c hc
  obtain known := h c hc
  rw [commit]
  by_cases e : c = k
  · subst c
    rw [show cap n (k+1) k = BitVec.ofNat 64 n by simp [cap],
        show pointers (insert b k a) (k+1) k = a by simp [pointers,insert]]
    exact ⟨Has.keep (written (by omega) _ _) fit (by omega) (by omega) (by omega) _,
      written (by omega) _ _,
      Has.keep (known.2.2.keep fit (by omega) (by omega) (by omega) _)
        fit (by omega) (by omega) (by omega) _⟩
  · have iff : c < k+1 ↔ c < k := by omega
    rw [show cap n (k+1) c = cap n k c by simp [cap,iff],
        show pointers (insert b k a) (k+1) c = pointers b k c by simp [pointers,insert,e,iff]]
    exact Slot.keep (known.keep fit hc (by omega) (by omega) _) fit hc (by omega) (by omega) _

theorem Grid.same (h : Grid m p n k b)
    (eq : ∀ i, i < 192 → z (offset p i) = m (offset p i)) :
    Grid z p n k b := by
  intro c hc
  obtain ⟨cap,ptr,len⟩ := h c hc
  exact ⟨fun i hi => (eq _ (by omega)).trans (cap i hi),
         fun i hi => (eq _ (by omega)).trans (ptr i hi),
         fun i hi => (eq _ (by omega)).trans (len i hi)⟩

theorem Grid.empty (h : Grid m p n k b) (hk : k < 8) :
    read64 m (offset p (24*k)) = some 0 ∧
    read64 m (offset p (24*k+8)) = some (BitVec.ofNat 64 (width k)) ∧
    read64 m (offset p (24*k+16)) = some 0 := by
  obtain ⟨a,l,t⟩ := h k hk
  exact ⟨by simpa [cap] using a.load,by simpa [pointers] using l.load,t.load⟩

theorem commitOutside (fit : p.toNat + 192 ≤ 2^64) (hk : k < 8)
    (missed : q.toNat < p.toNat ∨ p.toNat + 192 ≤ q.toNat) (m : Memory) (a t : Word) :
    commit m p k a t q = m q := by
  rw [commit,miss (by omega) _ _ (by omega),miss (by omega) _ _ (by omega)]

theorem initOutside (fit : p.toNat + 192 ≤ 2^64)
    (missed : q.toNat < p.toNat ∨ p.toNat + 192 ≤ q.toNat)
    (m : Memory) (hk : k ≤ 8) : init m p k q = m q := by
  induction k with
  | zero => rfl
  | succ c ih =>
    rw [init,miss (by omega) _ _ (by omega),commitOutside fit (by omega) missed]
    exact ih (by omega)

#print axioms Grid.next
#print axioms Grid.same
#print axioms Grid.empty
#print axioms commitOutside
#print axioms initOutside
end NiuePay.A64.Deferred.Capture.Projection.Acquire
