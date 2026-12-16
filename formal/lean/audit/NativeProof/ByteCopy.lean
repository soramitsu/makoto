import audit.NativeProof.ByteReserve

/-!
Byte-vector extension after a successful reservation on a 64-bit process.
The source denotes a readable, disjoint loan. A nonempty memcpy overwrites
exactly the indicated destination range with the first count source bytes.
As in ByteReserve, one owned block includes its spare capacity.
-/
namespace NativeProof.ByteCopy

open ByteReserve

def values (src : List UInt8) : List Int :=
  src.map (fun x => x.toNat)

def copyRange (dst src : List UInt8) (offset count : Nat) : List UInt8 :=
  (dst.take offset ++ src.take count) ++ dst.drop (offset + count)

/-- The flag records whether memcpy ran. None denotes a guard fault. -/
def nativeCopy (b : Block) (src : List UInt8) : Option (Block × Bool) :=
  let count := BitVec.ofNat 64 src.length
  let used := BitVec.ofNat 64 b.len
  let cap := BitVec.ofNat 64 b.bytes.length
  if count > cap - used then none
  else
    let block := if count = 0 then b.bytes
      else copyRange b.bytes src used.toNat (count * 1).toNat
    some (⟨b.ptr, (used + count).toNat, block⟩, decide (count ≠ 0))

/-- The interpreter clones the source sequence and checks the sum
before extending the logical vector. The size_t sum is proved in range. -/
def interpCopy (v : Makoto.V2.Vec Int) (s : List Int) : Option (Makoto.V2.Vec Int) :=
  match checkedAdd v.elems.length s.length with
  | none => none
  | some after =>
    if after > v.cap.toNat then none
    else some { v with elems := v.elems ++ s }

def appended (b : Block) (src : List UInt8) : Block :=
  ⟨b.ptr, b.len + src.length, (b.bytes.take b.len ++ src) ++ b.bytes.drop (b.len + src.length)⟩

/-- A nonempty copy has a real destination. Every written offset fits
a signed pointer difference, and the new length fits a machine word. -/
theorem span {b : Block} {src : List UInt8} (h : b.valid)
    (room : b.len + src.length ≤ b.bytes.length) :
    b.len + src.length < 2 ^ 64 ∧
    (0 < src.length → b.ptr ≠ none ∧
      ∀ i, i < src.length → b.len + i < b.bytes.length ∧ b.len + i < 2 ^ 63) := by
  obtain ⟨_, bounded, nonnull⟩ := h
  unfold limit at bounded
  refine ⟨by omega, fun many => ⟨fun null => ?_, fun i hi => by omega⟩⟩
  have := nonnull null
  omega

theorem nativeAppend {b : Block} {src : List UInt8} (h : b.valid)
    (room : b.len + src.length ≤ b.bytes.length) :
    nativeCopy b src = some (appended b src, decide (src.length ≠ 0)) := by
  have safe := (span h room).1
  have used := h.1
  have bound := h.2.1
  unfold limit at bound
  have cap : (BitVec.ofNat 64 b.bytes.length).toNat = b.bytes.length :=
    Nat.mod_eq_of_lt (by omega)
  have len : (BitVec.ofNat 64 b.len).toNat = b.len :=
    Nat.mod_eq_of_lt (by omega)
  have count : (BitVec.ofNat 64 src.length).toNat = src.length :=
    Nat.mod_eq_of_lt (by omega)
  have valid : BitVec.ofNat 64 b.len ≤ BitVec.ofNat 64 b.bytes.length := by
    rw [BitVec.le_def, len, cap]
    exact used
  have space : ¬BitVec.ofNat 64 src.length >
      BitVec.ofNat 64 b.bytes.length - BitVec.ofNat 64 b.len := by
    rw [gt_iff_lt, BitVec.lt_def, BitVec.toNat_sub_of_le valid, cap, len, count]
    omega
  have zero : BitVec.ofNat 64 src.length = 0 ↔ src.length = 0 := by
    rw [← BitVec.toNat_inj, count]
    rfl
  have mul : BitVec.ofNat 64 src.length * 1 = BitVec.ofNat 64 src.length := BitVec.mul_one _
  simp only [nativeCopy, if_neg space, BitVec.toNat_add, mul,
    count, len, Nat.mod_eq_of_lt safe, zero, ne_eq]
  by_cases empty : src.length = 0
  · have nil := List.length_eq_zero_iff.mp empty
    subst src
    simp [appended]
  · simp [appended, copyRange, empty]

theorem emptyCopy {b : Block} (h : b.valid) : nativeCopy b [] = some (b, false) := by
  rw [nativeAppend h (by simpa using h.1)]
  simp [appended]

theorem capacity {b : Block} {src : List UInt8} (h : b.valid)
    (room : b.len + src.length ≤ b.bytes.length) :
    (appended b src).bytes.length = b.bytes.length := by
  simp only [appended, List.length_append, List.length_take,
    Nat.min_eq_left h.1, List.length_drop]
  omega

theorem preserved {b : Block} {src : List UInt8} (h : b.valid)
    (room : b.len + src.length ≤ b.bytes.length) :
    (appended b src).valid ∧ (appended b src).ptr = b.ptr ∧
    (appended b src).len = b.len + src.length ∧
    (appended b src).bytes.drop (b.len + src.length) = b.bytes.drop (b.len + src.length) := by
  have size : (b.bytes.take b.len ++ src).length = b.len + src.length := by
    simp [Nat.min_eq_left h.1]
  refine ⟨?_, rfl, rfl, ?_⟩
  · unfold Block.valid
    rw [capacity h room]
    exact ⟨room, h.2⟩
  · simp only [appended, List.drop_append_of_le_length (Nat.le_of_eq size.symm)]
    rw [← size, List.drop_length, List.nil_append]

theorem payload {b : Block} (h : b.valid) (src : List UInt8) :
    (appended b src).view.elems = b.view.elems ++ values src := by
  have size : (b.bytes.take b.len ++ src).length = b.len + src.length := by
    simp [Nat.min_eq_left h.1]
  simp only [appended, Block.view, values, List.take_append_of_le_length (Nat.le_of_eq size.symm)]
  rw [← size, List.take_length, List.map_append]

/-- Precondition and both postconditions in std/intrinsics.spec.mkt. -/
theorem primitiveContract {b : Block} {src : List UInt8} (h : b.valid)
    (room : Makoto.Seq.len b.view.elems + Makoto.Seq.len (values src) ≤ Makoto.V2.cap b.view) :
    ∃ out, nativeCopy b src = some (out, decide (src.length ≠ 0)) ∧
      out.valid ∧ out.view.elems = Makoto.Seq.concat b.view.elems (values src) ∧
      Makoto.V2.cap out.view = Makoto.V2.cap b.view ∧
      interpCopy b.view (values src) = some out.view := by
  have cap : Makoto.V2.cap b.view = (b.bytes.length : Int) := rfl
  have size : (values src).length = src.length := by simp [values]
  unfold Makoto.Seq.len at room
  rw [viewLength h, size, cap] at room
  have fits : b.len + src.length ≤ b.bytes.length := by omega
  have after : (appended b src).view.cap = b.view.cap := by
    simp only [Block.view, capacity h fits]
  refine ⟨appended b src, nativeAppend h fits, (preserved h fits).1, payload h src, after, ?_⟩
  have capNat : b.view.cap.toNat = b.bytes.length := by simp [Block.view]
  simp only [interpCopy, checkedAdd, size, viewLength h, if_pos (span h fits).1,
    capNat, if_neg (Nat.not_lt.mpr fits)]
  have elems := payload h src
  exact congrArg some (by rw [← elems, ← after])

/-- A successful reservation supplies the exact copy premise. The
payload is expressed using the original vector, before either operation. -/
theorem reserveThenCopy {b : Block} (h : b.valid)
    (src : List UInt8) (n : Word) (allocation : Option Nat)
    (count : n.toNat = src.length) (ok : (native b n allocation).ok = true) :
    ∃ out, nativeCopy (native b n allocation).state src = some (out, decide (src.length ≠ 0)) ∧
      out.valid ∧ out.view.elems = Makoto.Seq.concat b.view.elems (values src) ∧
      out.view.cap = (native b n allocation).state.view.cap ∧
      interpCopy (interp b.view n allocation.isSome).state (values src) = some out.view := by
  obtain ⟨valid, agreement⟩ := refinement h n allocation
  obtain ⟨before, enough, _⟩ := nativeContract h n allocation
  specialize enough ok
  simp only [observe] at before enough
  have size : Makoto.Seq.len (values src) = (n.toNat : Int) := by
    simp [Makoto.Seq.len, values, count]
  obtain ⟨out, copied, good, contents, cap, model⟩ :=
    primitiveContract (src := src) valid (by rw [before, size]; exact enough)
  rw [before] at contents
  rw [← agreement]
  exact ⟨out, copied, good, contents, cap, model⟩

/-- If the full sum is representable but too large, both guards
reject the transfer before writing the destination. -/
theorem rejectShort {b : Block} (h : b.valid) (src : List UInt8)
    (representable : b.len + src.length < 2 ^ 64) (full : b.bytes.length < b.len + src.length) :
    nativeCopy b src = none ∧ interpCopy b.view (values src) = none := by
  have used := h.1
  have cap : (BitVec.ofNat 64 b.bytes.length).toNat = b.bytes.length :=
    Nat.mod_eq_of_lt (by omega)
  have len : (BitVec.ofNat 64 b.len).toNat = b.len := Nat.mod_eq_of_lt (by omega)
  have count : (BitVec.ofNat 64 src.length).toNat = src.length := Nat.mod_eq_of_lt (by omega)
  have valid : BitVec.ofNat 64 b.len ≤ BitVec.ofNat 64 b.bytes.length := by
    rw [BitVec.le_def, len, cap]
    exact used
  have over : BitVec.ofNat 64 src.length >
      BitVec.ofNat 64 b.bytes.length - BitVec.ofNat 64 b.len := by
    rw [gt_iff_lt, BitVec.lt_def, BitVec.toNat_sub_of_le valid, cap, len, count]
    omega
  have capNat : b.view.cap.toNat = b.bytes.length := by simp [Block.view]
  have size : (values src).length = src.length := by simp [values]
  simp only [nativeCopy, if_pos over, interpCopy, checkedAdd, size, capNat, viewLength h,
    if_pos representable, if_pos full, and_self]

/-- Key and value copies both start with zero capacity. A successful
read fills the entire fresh block. An empty slice needs neither a new
allocation nor a memcpy, even when the allocator would answer no. -/
theorem freshRead (ptr : Option Nat) (src : List UInt8) (n : Word) (allocation : Option Nat)
    (count : n.toNat = src.length)
    (ok : (native ⟨ptr, 0, []⟩ n allocation).ok = true) :
    let reserved := native ⟨ptr, 0, []⟩ n allocation
    reserved.attempts = (if src.length = 0 then 0 else 1) ∧
      nativeCopy reserved.state src =
        some (⟨reserved.state.ptr, src.length, src⟩, decide (src.length ≠ 0)) := by
  have start : (Block.mk ptr 0 []).valid := by simp [Block.valid]
  have valid := (refinement start n allocation).1
  dsimp only
  by_cases empty : src.length = 0
  · have unchanged := noGrowth start n allocation (by simp [count, empty])
    rw [unchanged, List.length_eq_zero_iff.mp empty]
    simp [emptyCopy start]
  · have positive : 0 < n.toNat := by omega
    have fits : n.toNat ≤ limit := by
      by_cases large : limit < n.toNat
      · rw [aboveLimit start n allocation (by simpa using large)] at ok
        contradiction
      · omega
    cases allocation with
    | none =>
      rw [allocatorFailure start n (by simpa using positive) (by simpa using fits)] at ok
      contradiction
    | some fresh =>
      have allocated := zeroCapacity ptr n fresh positive fits
      rw [allocated] at valid ⊢
      have room : 0 + src.length ≤ (List.replicate n.toNat (0 : UInt8)).length := by
        simp [count]
      rw [nativeAppend valid room]
      simp [appended, empty, count]

run_cmd do
  checkNativeProofAxioms ``span
  checkNativeProofAxioms ``nativeAppend
  checkNativeProofAxioms ``emptyCopy
  checkNativeProofAxioms ``capacity
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``payload
  checkNativeProofAxioms ``primitiveContract
  checkNativeProofAxioms ``reserveThenCopy
  checkNativeProofAxioms ``rejectShort
  checkNativeProofAxioms ``freshRead

end NativeProof.ByteCopy
