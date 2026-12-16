import ProjectionBuffer
import CaptureHeap
import DeltaStream

/-!
After a short batch, the preallocated capacity may exceed twice the
length. Packed's growth bound then need not hold. Restrict only the
capacity in the proof view. The installed heap is unchanged, while
allocation and separation still hold for the original full capacities.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch ColumnMemory
open DeltaStream (shape)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {old out : Vectors} {rs : List Receipt} {b : Bases}

private def trim (vs : Vectors) : Vectors := fun c => {vs c with cap := (vs c).len}

private theorem trimmed (state : Reused old out rs) :
    Represents (trim out) (rs.map project) := by
  intro c hc
  refine ⟨(state.size c hc).trans (List.length_map project).symm, Nat.le_refl _, ?_, ?_⟩
  · change (out c).len ≤ max 8 (2*(out c).len)
    omega
  · intro k r found i hi
    have index := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_map] at index
    have bound := Nat.mul_le_mul_right (stride (wide c)) index
    rw [Nat.succ_mul] at bound
    exact (state.live c hc _ (by omega)).trans ((directPacked rs c hc).bytes k r found i hi)

/-- Keeping the original bases is legal for the next refill. -/
theorem reusable (state : Reused old out rs) (alloc : Allocated old b) :
    Allocated out b := by
  have same : ∀ c, c < 8 → allocation out b c = allocation old b c := by
    intro c hc
    rw [allocation, state.capacity c hc, allocation]
  refine ⟨?_, alloc.aligned, ?_⟩
  · intro c hc
    rw [same c hc]
    exact alloc.fits c hc
  · intro c hc d hd ne
    rw [same c hc, same d hd]
    exact alloc.apart c hc d hd ne

private theorem restricted (state : Reused old out rs)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) (alloc : Allocated old b) :
    Allocated (trim out) b := by
  have bound : ∀ c, c < 8 → (allocation (trim out) b c).stop ≤ (allocation old b c).stop := by
    intro c hc
    change (b c).toNat + (out c).len * stride (wide c) ≤
      (b c).toNat + (old c).cap * stride (wide c)
    rw [state.size c hc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (fits c hc)) _
  refine ⟨fun c hc => Nat.lt_of_le_of_lt (bound c hc) (alloc.fits c hc), alloc.aligned, ?_⟩
  intro c hc d hd ne
  rcases alloc.apart c hc d hd ne with left | right
  · exact .inl (Nat.le_trans (bound c hc) left)
  · exact .inr (Nat.le_trans (bound d hd) right)

theorem backed (state : Reused old out rs) (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap)
    (alloc : Allocated old b) (small : rs.length ≤ 65535) (m : Memory) :
    Backing (heap out b m) b (shape rs.length) (rs.map project) := by
  have size : (rs.map project).length = (shape rs.length).kind.toNat := by
    rw [List.length_map, shape, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have same : heap (trim out) b m = heap out b m := rfl
  rw [← same]
  exact backing (trimmed state) size (restricted state fits alloc) m

/-- Each byte read across two successful refills agrees even when
the old column bytes, heap, base addresses and receipt encodings differ. -/
theorem sameByte {old' out' : Vectors} {rs' : List Receipt} {b' : Bases}
    (left : Reused old out rs) (right : Reused old' out' rs')
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap)
    (fits' : ∀ c, c < 8 → rs'.length ≤ (old' c).cap)
    (alloc : Allocated old b) (alloc' : Allocated old' b')
    (small : rs.length ≤ 65535) (same : rs.map project = rs'.map project)
    (m m' : Memory) (k : Nat) (hk : k < rs.length)
    (c : Nat) (hc : c < 8) (i : Nat) (hi : i < stride (wide c)) :
    heap out b m (BitVec.ofNat 64 ((b c).toNat + k * stride (wide c) + i)) =
      heap out' b' m' (BitVec.ofNat 64 ((b' c).toNat + k * stride (wide c) + i)) := by
  have len := congrArg List.length same
  rw [List.length_map, List.length_map] at len
  have a := backed left fits alloc small m
  have z := backed right fits' alloc' (by omega) m'
  have found := List.getElem?_eq_getElem (l := rs.map project) (i := k)
    (by rw [List.length_map]; exact hk)
  exact (a.initialized _ _ found c hc i hi).trans
    (z.initialized k _ (by rw [← same]; exact found) c hc i hi).symm

/-- The byte reader reconstructs each projected row. Its physical
addresses stay inside the current lengths, even in a reused buffer. -/
theorem readable (state : Reused old out rs) (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap)
    (alloc : Allocated old b) (small : rs.length ≤ 65535) (m : Memory)
    (k : Nat) (hk : k < rs.length) :
    Reads (heap out b m) b (shape rs.length) (rs.map project)
      0 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 k) (project rs[k]) := by
  have size : (BitVec.ofNat 64 rs.length).toNat = rs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have index : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have range : validRange (shape rs.length) 0 (BitVec.ofNat 64 rs.length) := by
    refine ⟨Nat.zero_le _, ?_, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [size]
    omega
  obtain ⟨r, read⟩ := selectedRow (j := BitVec.ofNat 64 k) (backed state fits alloc small m)
    range (by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr range.1), index, size,
        show (0 : Word).toNat = 0 by rfl, Nat.sub_zero]
      exact hk)
  have src := read.source
  rw [index, show (0 : Word).toNat = 0 by rfl, Nat.zero_add, List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some] at src
  rw [Option.some.inj src]
  exact read

#print axioms reusable
#print axioms backed
#print axioms sameByte
#print axioms readable
end NiuePay.A64.Deferred.Capture.Projection
