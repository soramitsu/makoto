import AcquireTypes

/-!
Each slot has three little-endian words. Initialize in increasing
address order, then store only capacity and pointer after acquisition.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

abbrev cap (n k c : Nat) := BitVec.ofNat 64 (if c < k then n else 0)

def Has (m : Memory) (p : Word) (d : Nat) (w : Word) :=
  ∀ j, j < 8 → m (offset p (d+j)) = some (lane w j)

def Slot (m : Memory) (p : Word) (c : Nat) (size ptr : Word) :=
  Has m p (24*c) size ∧ Has m p (24*c+8) ptr ∧ Has m p (24*c+16) 0

def Grid (m : Memory) (p : Word) (n k : Nat) (b : Bases) :=
  ∀ c, c < 8 → Slot m p c (cap n k c) (pointers b k c)

abbrev store (m : Memory) (p : Word) (d : Nat) (w : Word) :=
  write64 m (offset p d) w

def commit (m : Memory) (p : Word) (c : Nat) (size ptr : Word) :=
  store (store m p (24*c) size) p (24*c + 8) ptr

def init (m : Memory) (p : Word) : Nat → Memory
  | 0 => m
  | c+1 => store (commit (init m p c) p c 0 (BitVec.ofNat 64 (width c))) p (24*c+16) 0

variable {p q w : Word} {m : Memory} {d t i n k c : Nat} {b : Bases}

theorem addr {a : Word} {i : Nat} (fit : a.toNat + i < 2^64) :
    (offset a i).toNat = a.toNat + i := Bytes.offsetExact fit

theorem Has.load (h : Has m p d w) : read64 m (offset p d) = some w := by
  apply littleEndian
  intro j hj
  rw [show offset (offset p d) j = offset p (d+j) by
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]]
  exact h j hj

theorem written (fit : p.toNat + d + 8 ≤ 2^64) (m : Memory) (w : Word) :
    Has (store m p d w) p d w := by
  intro j hj
  rw [store,write64,addr (by omega),addr (by omega),
    if_pos (by omega),show p.toNat + (d+j) - (p.toNat + d) = j by omega]

theorem miss (fit : p.toNat + d + 8 ≤ 2^64) (m : Memory) (w : Word)
    (outside : q.toNat < p.toNat + d ∨ p.toNat + d + 8 ≤ q.toNat) :
    store m p d w q = m q := by
  rw [store,write64,addr (by omega),if_neg (by omega)]

theorem Has.keep (h : Has m p d w) (fit : p.toNat + 192 ≤ 2^64)
    (hd : d+8 ≤ 192) (ht : t+8 ≤ 192) (sep : d+8 ≤ t ∨ t+8 ≤ d) (y : Word) :
    Has (store m p t y) p d w := by
  intro j hj
  exact (miss (by omega) m y (by rw [addr (by omega)]; omega)).trans (h j hj)

theorem Slot.keep {a r : Word} (h : Slot m p c a r) (fit : p.toNat + 192 ≤ 2^64)
    (hc : c < 8) (ht : t+8 ≤ 192) (sep : 24*c+24 ≤ t ∨ t+8 ≤ 24*c) (y : Word) :
    Slot (store m p t y) p c a r :=
  ⟨h.1.keep fit (by omega) ht (by omega) y, h.2.1.keep fit (by omega) ht (by omega) y,
    h.2.2.keep fit (by omega) ht (by omega) y⟩

theorem initial (fit : p.toNat + 192 ≤ 2^64) (m : Memory) (bound : k ≤ 8) (hc : c < k) :
    Slot (init m p k) p c 0 (BitVec.ofNat 64 (width c)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [init,commit]
    by_cases e : c = k
    · subst k
      refine ⟨Has.keep ?_ fit (by omega) (by omega) (by omega) _,
              Has.keep ?_ fit (by omega) (by omega) (by omega) _,written (by omega) _ _⟩
      · exact (written (by omega) _ _).keep fit (by omega) (by omega) (by omega) _
      · exact written (by omega) _ _
    · have a := ih (by omega) (by omega)
      exact Slot.keep (Slot.keep (a.keep fit (by omega) (by omega) (by omega) _)
        fit (by omega) (by omega) (by omega) _) fit (by omega) (by omega) (by omega) _

theorem fresh (fit : p.toNat + 192 ≤ 2^64) (m : Memory) (n : Nat) (b : Bases) :
    Grid (init m p 8) p n 0 b := by
  intro c hc
  simpa [cap,pointers] using initial fit m (by decide : 8 ≤ 8) hc

theorem Grid.live (h : Grid m p n k b) (fit : p.toNat + 192 ≤ 2^64)
    (aligned : p.toNat % 8 = 0) (z : Memory) :
    Pusher.LiveHeaders m p (vectors n k b z) (pointers b k) :=
  ⟨fit,aligned,fun c hc => (h c hc).1,fun c hc => (h c hc).2.1,fun c hc => (h c hc).2.2⟩

#print axioms addr
#print axioms Has.load
#print axioms written
#print axioms miss
#print axioms Has.keep
#print axioms Slot.keep
#print axioms initial
#print axioms fresh
#print axioms Grid.live
end NiuePay.A64.Deferred.Capture.Projection.Acquire
