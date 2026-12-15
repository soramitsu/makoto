import CaptureHeap

/-!
The six paired SIMD moves copy the eight 24-byte Rust Vec headers
from the builder's scratch area to the result. Offsets are byte
offsets. Each header contains capacity, data address and length.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Move := Nat × Nat

def moves : List Move :=
  [(128,128),(160,160),(64,64),(96,96),(0,0),(32,32)]

def scratch (v : Vectors) (b : Bases) (k : Nat) : Byte :=
  let c := k / 24
  let field := k % 24 / 8
  let word := if field = 0 then BitVec.ofNat 64 (v c).cap
    else if field = 1 then b c else BitVec.ofNat 64 (v c).len
  lane word (k % 8)

def move (v : Vectors) (b : Bases) (i : Nat) (old : Option Byte) (op : Move) :=
  if op.2 ≤ i ∧ i < op.2 + 32 then some (scratch v b (op.1 + (i-op.2))) else old

def copyBytes (ops : List Move) (v : Vectors) (b : Bases) (m : Memory) (addr : Word) :
    Memory := fun q =>
  if addr.toNat ≤ q.toNat ∧ q.toNat < addr.toNat + 192 then
    ops.foldl (move v b (q.toNat - addr.toNat)) (m q)
  else m q

theorem moved (v : Vectors) (b : Bases) (i : Nat) (hi : i < 192) (x : Option Byte) :
    moves.foldl (move v b i) x = some (scratch v b i) := by
  have matched : ∀ j, move v b i (some (scratch v b i)) (j,j) = some (scratch v b i) := by
    intro j
    simp only [move]
    split
    · rw [show j + (i-j) = i by omega]
    · rfl
  have picked : ∀ j z, j ≤ i → i < j + 32 →
      move v b i z (j,j) = some (scratch v b i) := by
    intro j z lo top
    simp only [move, if_pos (And.intro lo top)]
    rw [show j + (i-j) = i by omega]
  simp only [moves, List.foldl_cons, List.foldl_nil]
  by_cases t : i < 32
  · rw [picked 0 _ (by omega) t, matched]
  by_cases t : i < 64
  · rw [picked 32 _ (by omega) t]
  by_cases t : i < 96
  · rw [picked 64 _ (by omega) t, matched, matched, matched]
  by_cases t : i < 128
  · rw [picked 96 _ (by omega) t, matched, matched]
  by_cases t : i < 160
  · rw [picked 128 _ (by omega) t, matched, matched, matched, matched, matched]
  rw [picked 160 _ (by omega) hi, matched, matched, matched, matched]

theorem untouched (ops : List Move) (v : Vectors) (b : Bases) (m : Memory) {addr q : Word}
    (outside : ¬(ClosureMemory.vectorArea addr).contains q) :
    copyBytes ops v b m addr q = m q := if_neg outside

variable {v : Vectors} {b : Bases} {addr : Word} {m : Memory}
  {n : Lengths} {rows : List Row}

theorem position {k : Nat} (fits : addr.toNat + k < 2^64) :
    (offset addr k).toNat = addr.toNat + k := Bytes.offsetExact fits

theorem headerByte (fit : addr.toNat + 192 ≤ 2^64) (k : Nat) (hi : k < 192) :
    copyBytes moves v b m addr (offset addr k) = some (scratch v b k) := by
  unfold copyBytes
  rw [position (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  exact moved v b k hi _

theorem layout (v : Vectors) (b : Bases) (j i : Nat) (hi : i < 8) :
    scratch v b (24*j+i) = lane (BitVec.ofNat 64 (v j).cap) i ∧
    scratch v b (24*j+8+i) = lane (b j) i ∧
    scratch v b (24*j+16+i) = lane (BitVec.ofNat 64 (v j).len) i := by
  simp only [scratch,
    show (24*j+i)/24 = j by omega, show (24*j+8+i)/24 = j by omega,
    show (24*j+16+i)/24 = j by omega,
    show (24*j+i)%24/8 = 0 by omega, show (24*j+8+i)%24/8 = 1 by omega,
    show (24*j+16+i)%24/8 = 2 by omega,
    show (24*j+i)%8 = i by omega, show (24*j+8+i)%8 = i by omega,
    show (24*j+16+i)%8 = i by omega]
  exact ⟨rfl,rfl,rfl⟩

private theorem common {count : Word} {j : Nat} {w : Word}
    (h : lengthAt (sliceLengths count) j = some w) : j < 8 ∧ w = count := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨by decide, (Option.some.inj h).symm⟩
  | _+8 => contradiction

theorem header (ok : Represents v rows) (sz : rows.length = n.kind.toNat)
    (fit : addr.toNat + 192 ≤ 2^64) (aligned : addr.toNat % 8 = 0) (m : Memory) (b : Bases) :
    ClosureMemory.Header (copyBytes moves v b m addr) addr b (sliceLengths n.kind) := by
  refine ⟨fit, aligned, ?_, ?_⟩
  · intro j hj i hi
    rw [headerByte fit _ (by omega), (layout v b j i hi).2.1]
  · intro j w h i hi
    obtain ⟨hj, rfl⟩ := common h
    rw [headerByte fit _ (by omega), (layout v b j i hi).2.2, (ok j hj).size,
      sz, BitVec.ofNat_toNat, BitVec.setWidth_eq]

#print axioms moved
#print axioms untouched
#print axioms headerByte
#print axioms layout
#print axioms header
end NiuePay.A64.Deferred.Capture
