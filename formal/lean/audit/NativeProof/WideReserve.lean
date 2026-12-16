import audit.NativeProof.ByteReserve

/-!
Process vectors on a 64-bit target. Both plans describe capacity in
elements. The allocator receives bytes. The caller supplies a nonzero
element stride equal to the emitted C size, including any padding.
-/
namespace NativeProof.WideReserve

open ByteReserve (Word limit checkedAdd Block)

inductive Plan where
  | fits
  | refuse
  | request (next : Nat)
  deriving DecidableEq, Repr

def slots (stride : Nat) : Nat := limit / stride

def nativePlan (len cap n stride : Word) : Plan :=
  let lim : Word := 4611686018427387904 / stride
  if n ≤ cap - len then .fits
  else if len > lim ∨ n > lim - len then .refuse
  else
    let want := len + n
    let next := if cap ≤ lim / 2 ∧ cap * 2 > want then cap * 2 else want
    .request next.toNat

def interpPlan (len cap n stride : Nat) : Plan :=
  match checkedAdd len n with
  | none => .refuse
  | some want =>
    if want ≤ cap then .fits
    else if want ≤ slots stride then
      .request (if cap ≤ slots stride / 2 ∧ cap * 2 > want then cap * 2 else want)
    else .refuse

private theorem ceiling (stride : Nat) : slots stride ≤ 2 ^ 62 :=
  Nat.div_le_self _ _

private theorem checkedPlan (len cap n stride : Nat) (bound : cap < 2 ^ 64) :
    interpPlan len cap n stride =
      if len + n ≤ cap then .fits
      else if len + n ≤ slots stride then
        .request (if cap ≤ slots stride / 2 ∧ cap * 2 > len + n then cap * 2 else len + n)
      else .refuse := by
  by_cases h : len + n < 2 ^ 64
  · simp [interpPlan, checkedAdd, h]
  · have safe := ceiling stride
    have large : ¬len + n ≤ slots stride := by omega
    have full : ¬len + n ≤ cap := by omega
    simp [interpPlan, checkedAdd, h, full, large]

private theorem sizeGuard (len n lim : Word) :
    (len > lim ∨ n > lim - len) ↔ lim.toNat < len.toNat + n.toNat := by
  by_cases short : len ≤ lim
  · simp only [gt_iff_lt, BitVec.lt_def, BitVec.toNat_sub_of_le short]
    have := BitVec.le_def.mp short
    omega
  · rw [BitVec.le_def] at short
    simp only [gt_iff_lt, BitVec.lt_def]
    omega

/-- The fit check runs first, even on an over-limit capacity. On growth
both the requested sum and doubled capacity are representable. -/
theorem agree (len cap n stride : Word) (valid : len ≤ cap) (_positive : stride ≠ 0) :
    nativePlan len cap n stride = interpPlan len.toNat cap.toNat n.toNat stride.toNat := by
  have lm : ((4611686018427387904 : Word) / stride).toNat = slots stride.toNat := by
    rw [BitVec.toNat_udiv]
    rfl
  have two : (2 : Word).toNat = 2 := by decide
  have safe := ceiling stride.toNat
  have lenCap := BitVec.le_def.mp valid
  have spare : n ≤ cap - len ↔ len.toNat + n.toNat ≤ cap.toNat := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le valid]
    omega
  rw [checkedPlan _ _ _ _ cap.isLt]
  unfold nativePlan
  simp only [spare, sizeGuard, lm]
  split
  · rfl
  split
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega : len.toNat + n.toNat ≤ slots stride.toNat)]
    have lt : len.toNat + n.toNat < 2 ^ 64 := by omega
    have dbl : (cap * 2).toNat = cap.toNat * 2 := by
      rw [BitVec.toNat_mul, two, Nat.mod_eq_of_lt]
      omega
    simp only [BitVec.le_def, BitVec.toNat_udiv, lm, two, gt_iff_lt, BitVec.lt_def,
      dbl, BitVec.toNat_add, Nat.mod_eq_of_lt lt]
    split <;> simp only [dbl, BitVec.toNat_add, Nat.mod_eq_of_lt lt]

theorem requestBounds {len cap n stride : Word} {next : Nat}
    (valid : len ≤ cap) (positive : stride ≠ 0) (grow : nativePlan len cap n stride = .request next) :
    cap.toNat < len.toNat + n.toNat ∧ len.toNat + n.toNat ≤ next ∧ next ≤ slots stride.toNat := by
  rw [agree _ _ _ _ valid positive, checkedPlan _ _ _ _ cap.isLt] at grow
  split at grow
  · contradiction
  split at grow
  · injection grow with eq
    subst next
    split <;> omega
  · contradiction

private theorem stridePos {stride : Word} (h : stride ≠ 0) : 0 < stride.toNat :=
  Nat.pos_of_ne_zero (fun e => h (BitVec.eq_of_toNat_eq e))

/-- Both size arguments to mk_heap_realloc are exact. The smaller
of the two is the full old allocation, including unused capacity. -/
theorem requestBytes {len cap n stride : Word} {next : Nat}
    (valid : len ≤ cap) (positive : stride ≠ 0) (grow : nativePlan len cap n stride = .request next) :
    (cap * stride).toNat = cap.toNat * stride.toNat ∧
    (BitVec.ofNat 64 next * stride).toNat = next * stride.toNat ∧
    cap.toNat * stride.toNat < next * stride.toNat ∧ next * stride.toNat ≤ limit := by
  obtain ⟨full, enough, bound⟩ := requestBounds valid positive grow
  have fits := Nat.mul_le_of_le_div _ _ _ bound
  have larger := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le full enough) (stridePos positive)
  have safe := ceiling stride.toNat
  have lt : limit < 2 ^ 64 := by decide
  refine ⟨?_, ?_, larger, fits⟩
  · rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : next < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]

/-- Raw storage includes padding and spare slots. Under ByteReserve's
allocator and memory assumptions the live prefix is preserved. -/
theorem storage {len cap n stride : Word} {next : Nat}
    (valid : len ≤ cap) (positive : stride ≠ 0) (grow : nativePlan len cap n stride = .request next)
    (b : Block) (h : b.valid) (old : b.bytes.length = cap.toNat * stride.toNat) (fresh : Nat) :
    let newSize := (BitVec.ofNat 64 next * stride).toNat
    (b.reallocated newSize fresh).valid ∧
    (b.reallocated newSize fresh).bytes = b.bytes ++ List.replicate (newSize - b.bytes.length) 0 ∧
    (b.reallocated newSize fresh).view.elems = b.view.elems := by
  obtain ⟨_, size, growth, bound⟩ := requestBytes valid positive grow
  rw [← old] at growth
  dsimp only
  rw [size]
  obtain ⟨kept, view⟩ := ByteReserve.reallocatedView h growth bound fresh
  exact ⟨kept, ByteReserve.copyBytes h growth fresh, by rw [view]⟩

/-- State is capacity in slots. Only a call reaching the allocator
consumes its answer. -/
def reserve (len cap n stride : Word) (granted : Bool) : ByteReserve.Run Nat :=
  match nativePlan len cap n stride with
  | .fits => ⟨true, cap.toNat, 0⟩
  | .refuse => ⟨false, cap.toNat, 0⟩
  | .request next =>
    if granted then ⟨true, next, 1⟩ else ⟨false, cap.toNat, 1⟩

theorem noGrowth {len cap n stride : Word} (valid : len ≤ cap) (positive : stride ≠ 0)
    (room : len.toNat + n.toNat ≤ cap.toNat) (granted : Bool) :
    reserve len cap n stride granted = ⟨true, cap.toNat, 0⟩ := by
  unfold reserve
  rw [agree _ _ _ _ valid positive, checkedPlan _ _ _ _ cap.isLt, if_pos room]

theorem zeroRequest {len cap stride : Word} (valid : len ≤ cap) (positive : stride ≠ 0)
    (granted : Bool) :
    reserve len cap 0 stride granted = ⟨true, cap.toNat, 0⟩ :=
  noGrowth valid positive (by simpa using BitVec.le_def.mp valid) granted

theorem aboveLimit {len cap n stride : Word} (valid : len ≤ cap) (positive : stride ≠ 0)
    (bound : cap.toNat ≤ slots stride.toNat) (large : slots stride.toNat < len.toNat + n.toNat)
    (granted : Bool) :
    reserve len cap n stride granted = ⟨false, cap.toNat, 0⟩ := by
  unfold reserve
  rw [agree _ _ _ _ valid positive, checkedPlan _ _ _ _ cap.isLt, if_neg (by omega),
    if_neg (Nat.not_le_of_gt large)]

theorem allocatorFailure {len cap n stride : Word} (valid : len ≤ cap) (positive : stride ≠ 0)
    (full : cap.toNat < len.toNat + n.toNat) (fits : len.toNat + n.toNat ≤ slots stride.toNat) :
    reserve len cap n stride false = ⟨false, cap.toNat, 1⟩ := by
  unfold reserve
  rw [agree _ _ _ _ valid positive, checkedPlan _ _ _ _ cap.isLt,
    if_neg (Nat.not_le_of_gt full), if_pos fits]
  rfl

theorem capacity {len cap n stride : Word} (valid : len ≤ cap) (positive : stride ≠ 0)
    (bound : cap.toNat ≤ slots stride.toNat) (granted : Bool) :
    let r := reserve len cap n stride granted
    r.state ≤ slots stride.toNat ∧
    (r.ok = true → len.toNat + n.toNat ≤ r.state) ∧
    (r.ok = false → r.state = cap.toNat) := by
  unfold reserve
  cases plan : nativePlan len cap n stride with
  | fits =>
    rw [agree _ _ _ _ valid positive, checkedPlan _ _ _ _ cap.isLt] at plan
    split at plan
    · exact ⟨bound, fun _ => by assumption, by simp⟩
    · split at plan <;> contradiction
  | refuse => simp [bound]
  | request next =>
    obtain ⟨_, enough, fits⟩ := requestBounds valid positive plan
    cases granted <;> simp [bound, fits, enough]

/-- After a successful one-slot reserve, every byte of the element
at index len fits, and length increment and byte offset are exact. -/
theorem appendSafe {len cap stride : Word} (valid : len ≤ cap) (positive : stride ≠ 0)
    (bound : cap.toNat ≤ slots stride.toNat) (granted : Bool)
    (ok : (reserve len cap 1 stride granted).ok = true) :
    let after := (reserve len cap 1 stride granted).state
    len.toNat < after ∧ (len + 1).toNat = len.toNat + 1 ∧
    (len * stride).toNat = len.toNat * stride.toNat ∧
    (len * stride).toNat + stride.toNat ≤ after * stride.toNat ∧ after * stride.toNat ≤ limit := by
  obtain ⟨fits, room, _⟩ := capacity (n := 1) valid positive bound granted
  specialize room ok
  have one : (1 : Word).toNat = 1 := by decide
  rw [one] at room
  have bytes := Nat.mul_le_of_le_div _ _ _ fits
  have offset := Nat.mul_le_mul_right stride.toNat room
  rw [Nat.add_mul, Nat.one_mul] at offset
  have safe := ceiling stride.toNat
  have lt : limit < 2 ^ 64 := by decide
  dsimp only
  rw [BitVec.toNat_add, one, Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨room, rfl, rfl, offset, bytes⟩

/-- Entry is two 24-byte vector headers in the linked store. The
former unit-stride rule made a request 32 bytes over the heap limit. -/
theorem entryLimit :
    slots 48 = 96076792050570581 ∧
    96076792050570582 * 48 = limit + 32 ∧
    reserve 0 0 96076792050570582 48 true = ⟨false, 0, 0⟩ ∧
    interpPlan 0 0 96076792050570582 1 = .request 96076792050570582 := by
  refine ⟨by decide, by decide, rfl, by decide⟩

/-- The requested sum fits here. Only the proposed doubling is too
large, so growth must fall back to the exact requested capacity. -/
theorem entryDoubling :
    nativePlan 48038396025285291 48038396025285291 1 48 = .request 48038396025285292 ∧
    interpPlan 48038396025285291 48038396025285291 1 1 = .request 96076792050570582 := by
  decide

run_cmd do
  checkNativeProofAxioms ``agree
  checkNativeProofAxioms ``requestBounds
  checkNativeProofAxioms ``requestBytes
  checkNativeProofAxioms ``storage
  checkNativeProofAxioms ``noGrowth
  checkNativeProofAxioms ``zeroRequest
  checkNativeProofAxioms ``aboveLimit
  checkNativeProofAxioms ``allocatorFailure
  checkNativeProofAxioms ``capacity
  checkNativeProofAxioms ``appendSafe
  checkNativeProofAxioms ``entryLimit
  checkNativeProofAxioms ``entryDoubling

end NativeProof.WideReserve
