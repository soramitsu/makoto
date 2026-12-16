import Makoto.V2
import audit.NativeProof.AxiomCheck

/-!
Byte vectors on the 64-bit process heap. The native computation uses
unsigned machine words. The interpreter checks addition before comparing
the request with capacity. A request reaches the allocator exactly once.

Storage denotes one owned block, including unused capacity. The memory
model assumes a successful calloc returns a fresh zeroed block, memcpy
copies the specified number of bytes, and freeing a disjoint old block
does not affect the new one. No allocator success assumption is needed.
-/
namespace NativeProof.ByteReserve

abbrev Word := BitVec 64
def limit : Nat := 2 ^ 62

inductive Plan where
  | fits
  | refuse
  | request (bytes : Nat)
  deriving DecidableEq, Repr

/-- `mk_vec_grow` specialized to `sizeof(uint8_t) == 1`. -/
def nativePlan (len cap n : Word) : Plan :=
  let lim : Word := 4611686018427387904 / 1
  if n ≤ cap - len then .fits
  else if len > lim ∨ n > lim - len then .refuse
  else
    let want := len + n
    let next := if cap ≤ lim / 2 ∧ cap * 2 > want then cap * 2 else want
    .request next.toNat

/-- Rust `u64::checked_add` on the natural values of its arguments. -/
def checkedAdd (len n : Nat) : Option Nat :=
  if len + n < 2 ^ 64 then some (len + n) else none

def interpPlan (len cap n : Nat) : Plan :=
  match checkedAdd len n with
  | none => .refuse
  | some want =>
    if want ≤ cap then .fits
    else if want ≤ limit then
      .request (if cap ≤ limit / 2 ∧ cap * 2 > want then cap * 2 else want)
    else .refuse

private theorem limit_lt : limit < 2 ^ 64 := by decide

private theorem checkedPlan (len cap n : Nat) (bound : cap < 2 ^ 64) :
    interpPlan len cap n =
      if len + n ≤ cap then .fits
      else if len + n ≤ limit then
        .request (if cap ≤ limit / 2 ∧ cap * 2 > len + n then cap * 2 else len + n)
      else .refuse := by
  have safe := limit_lt
  by_cases h : len + n < 2 ^ 64
  · simp [interpPlan, checkedAdd, h]
  · have large : ¬len + n ≤ limit := by omega
    have full : ¬len + n ≤ cap := by omega
    simp [interpPlan, checkedAdd, h, full, large]

/-- Agreement includes over-limit input headers when `len ≤ cap`. The
first comparison must run before the size guard, even for those inputs. -/
theorem agree (len cap n : Word) (valid : len ≤ cap) :
    nativePlan len cap n = interpPlan len.toNat cap.toNat n.toNat := by
  have lm : ((4611686018427387904 : Word) / 1).toNat = limit := by decide
  have two : (2 : Word).toNat = 2 := by decide
  have safe := limit_lt
  have lenCap := BitVec.le_def.mp valid
  rw [checkedPlan _ _ _ cap.isLt]
  have spare : n ≤ cap - len ↔ len.toNat + n.toNat ≤ cap.toNat := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le valid]
    omega
  have refuse : len > (4611686018427387904 : Word) / 1 ∨
      n > (4611686018427387904 : Word) / 1 - len ↔ limit < len.toNat + n.toNat := by
    by_cases short : len ≤ (4611686018427387904 : Word) / 1
    · simp only [gt_iff_lt, BitVec.lt_def, BitVec.toNat_sub_of_le short, lm]
      have := BitVec.le_def.mp short
      omega
    · rw [BitVec.le_def, lm] at short
      simp only [gt_iff_lt, BitVec.lt_def, lm]
      omega
  unfold nativePlan
  simp only [spare, refuse]
  split
  · rfl
  split
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega : len.toNat + n.toNat ≤ limit)]
    have lt : len.toNat + n.toNat < 2 ^ 64 := by omega
    have dbl : (cap * 2).toNat = cap.toNat * 2 := by
      rw [BitVec.toNat_mul, two, Nat.mod_eq_of_lt]
      unfold limit at *
      omega
    simp only [BitVec.le_def, BitVec.toNat_udiv, lm, two, gt_iff_lt, BitVec.lt_def,
      dbl, BitVec.toNat_add, Nat.mod_eq_of_lt lt]
    split <;> simp only [dbl, BitVec.toNat_add, Nat.mod_eq_of_lt lt]

theorem allocationIff (len cap n next : Nat) :
    interpPlan len cap n = .request next ↔
    cap < len + n ∧ len + n ≤ limit ∧
      next = (if cap ≤ limit / 2 ∧ cap * 2 > len + n then cap * 2 else len + n) := by
  have safe := limit_lt
  by_cases h : len + n < 2 ^ 64
  · simp only [interpPlan, checkedAdd, if_pos h]
    split
    · simp only [reduceCtorEq, false_iff]; omega
    · split
      · simp only [Plan.request.injEq]
        constructor
        · intro e
          exact ⟨by omega, by omega, e.symm⟩
        · exact fun e => e.2.2.symm
      · simp only [reduceCtorEq, false_iff]; omega
  · have large : ¬len + n ≤ limit := by omega
    simp [interpPlan, checkedAdd, h, large]

theorem requestBounds {len cap n next : Nat}
    (h : interpPlan len cap n = .request next) :
    cap < next ∧ len + n ≤ next ∧ next ≤ limit := by
  obtain ⟨_, _, rfl⟩ := (allocationIff ..).mp h
  split <;> omega

theorem overflowRefused {len cap n : Word} (valid : len ≤ cap)
    (overflow : 2 ^ 64 ≤ len.toNat + n.toNat) :
    nativePlan len cap n = .refuse := by
  rw [agree _ _ _ valid]
  simp [interpPlan, checkedAdd, Nat.not_lt.mpr overflow]

/-- A pointer is either null or an abstract block identity. A vector
with zero capacity need not use any particular pointer representation. -/
structure Block where
  ptr : Option Nat
  len : Nat
  bytes : List UInt8

def Block.valid (b : Block) : Prop :=
  b.len ≤ b.bytes.length ∧ b.bytes.length ≤ limit ∧ (b.ptr = none → b.bytes.length = 0)

def Block.view (b : Block) : Makoto.V2.Vec Int :=
  ⟨(b.bytes.take b.len).map (fun x => x.toNat), b.bytes.length⟩

theorem viewLength {b : Block} (h : b.valid) : b.view.elems.length = b.len := by
  simp [Block.view, Nat.min_eq_left h.1]

/-- A zero capacity passes null, including when the empty pointer is
a sentinel. The process helper copies the smaller whole block. -/
def Block.copyCount (b : Block) (next : Nat) : Nat :=
  let old := if b.bytes.length = 0 then none else b.ptr
  if old.isSome then min b.bytes.length next else 0

def Block.reallocated (b : Block) (next fresh : Nat) : Block :=
  let count := b.copyCount next
  ⟨some fresh, b.len, b.bytes.take count ++ (List.replicate next 0).drop count⟩

theorem copyCount {b : Block} {next : Nat} (h : b.valid) (growth : b.bytes.length < next) :
    b.copyCount next = b.bytes.length := by
  unfold Block.copyCount
  split
  · simp_all
  · cases hp : b.ptr with
    | none => exact False.elim (by have := h.2.2 hp; contradiction)
    | some _ => simp [Nat.min_eq_left (Nat.le_of_lt growth)]

/-- All old bytes survive, including spare capacity. Only the new tail
remains zeroed. The empty case copies nothing. -/
theorem copyBytes {b : Block} {next : Nat} (h : b.valid) (growth : b.bytes.length < next)
    (fresh : Nat) :
    (b.reallocated next fresh).bytes =
      b.bytes ++ List.replicate (next - b.bytes.length) 0 := by
  simp [Block.reallocated, copyCount h growth]

theorem reallocatedView {b : Block} {next : Nat} (h : b.valid)
    (growth : b.bytes.length < next) (bounded : next ≤ limit) (fresh : Nat) :
    (b.reallocated next fresh).valid ∧
    (b.reallocated next fresh).view = { b.view with cap := (next : Int) } := by
  have used := h.1
  have size : (b.reallocated next fresh).bytes.length = next := by
    rw [copyBytes h growth, List.length_append, List.length_replicate]
    omega
  constructor
  · unfold Block.valid
    rw [size]
    exact ⟨Nat.le_trans used (Nat.le_of_lt growth), bounded, fun e => nomatch e⟩
  · unfold Block.view
    have len : (b.reallocated next fresh).len = b.len := rfl
    rw [size, len, copyBytes h growth, List.take_append_of_le_length used]

structure Run (α : Type) where
  ok : Bool
  state : α
  attempts : Nat

def observe (r : Run Block) : Run (Makoto.V2.Vec Int) :=
  ⟨r.ok, r.state.view, r.attempts⟩

def native (b : Block) (n : Word) (allocation : Option Nat) : Run Block :=
  match nativePlan (BitVec.ofNat 64 b.len) (BitVec.ofNat 64 b.bytes.length) n with
  | .fits => ⟨true, b, 0⟩
  | .refuse => ⟨false, b, 0⟩
  | .request next =>
    match allocation with
    | none => ⟨false, b, 1⟩
    | some fresh => ⟨true, b.reallocated next fresh, 1⟩

def interp (v : Makoto.V2.Vec Int) (n : Word) (allocation : Bool) :
    Run (Makoto.V2.Vec Int) :=
  match interpPlan v.elems.length v.cap.toNat n.toNat with
  | .fits => ⟨true, v, 0⟩
  | .refuse => ⟨false, v, 0⟩
  | .request next =>
    if allocation then ⟨true, { v with cap := (next : Int) }, 1⟩ else ⟨false, v, 1⟩

private theorem planOfBlock {b : Block} (h : b.valid) (n : Word) :
    nativePlan (BitVec.ofNat 64 b.len) (BitVec.ofNat 64 b.bytes.length) n =
      interpPlan b.len b.bytes.length n.toNat := by
  have cap := Nat.lt_of_le_of_lt h.2.1 limit_lt
  have len := Nat.lt_of_le_of_lt h.1 cap
  have ok : BitVec.ofNat 64 b.len ≤ BitVec.ofNat 64 b.bytes.length := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len,
      Nat.mod_eq_of_lt cap] using h.1
  rw [agree _ _ _ ok, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len,
    Nat.mod_eq_of_lt cap]

/-- The two executions agree on the returned flag, all visible bytes,
capacity and allocation count, for either answer from the allocator. -/
theorem refinement {b : Block} (h : b.valid) (n : Word) (allocation : Option Nat) :
    (native b n allocation).state.valid ∧
    observe (native b n allocation) = interp b.view n allocation.isSome := by
  unfold native interp
  have cap : b.view.cap.toNat = b.bytes.length := by simp [Block.view]
  rw [planOfBlock h, viewLength h, cap]
  cases plan : interpPlan b.len b.bytes.length n.toNat with
  | fits | refuse => exact ⟨h, rfl⟩
  | request next =>
    cases allocation with
    | none => exact ⟨h, rfl⟩
    | some fresh =>
      obtain ⟨growth, _, bounded⟩ := requestBounds plan
      obtain ⟨valid, view⟩ := reallocatedView h growth bounded fresh
      exact ⟨valid, by simp [observe, view]⟩

/-- Refusal preserves the entire old block and pointer, including
the case where a real allocation was attempted and failed. -/
theorem failureUnchanged (b : Block) (n : Word) (allocation : Option Nat)
    (failed : (native b n allocation).ok = false) :
    (native b n allocation).state = b := by
  unfold native at *
  cases plan : nativePlan (BitVec.ofNat 64 b.len) (BitVec.ofNat 64 b.bytes.length) n <;>
    cases allocation <;> simp [plan] at failed ⊢

/-- The three postconditions of `vec_try_reserve` on the rules-2 carrier. -/
def Contract (old : Makoto.V2.Vec Int) (n : Word) (r : Run (Makoto.V2.Vec Int)) : Prop :=
  r.state.elems = old.elems ∧
    (r.ok = true → Makoto.V2.cap r.state ≥ Makoto.Seq.len old.elems + (n.toNat : Int)) ∧
    (r.ok = false → Makoto.V2.cap r.state = Makoto.V2.cap old)

theorem interpContract (v : Makoto.V2.Vec Int) (allocated : Bool) (n : Word)
    (nonnegative : 0 ≤ v.cap) (cap : v.cap.toNat < 2 ^ 64) :
    Contract v n (interp v n allocated) := by
  unfold Contract interp Makoto.V2.cap Makoto.Seq.len
  cases plan : interpPlan v.elems.length v.cap.toNat n.toNat with
  | fits =>
    rw [checkedPlan _ _ _ cap] at plan
    split at plan
    · simp only [true_implies, Bool.true_eq_false, false_implies, and_true, true_and]
      omega
    · split at plan <;> contradiction
  | refuse => simp
  | request next =>
    have enough := (requestBounds plan).2.1
    cases allocated <;> simp <;> omega

theorem nativeContract {b : Block} (h : b.valid) (n : Word) (allocation : Option Nat) :
    Contract b.view n (observe (native b n allocation)) := by
  rw [(refinement h n allocation).2]
  apply interpContract
  · simp [Block.view]
  · simpa only [Block.view, Int.toNat_natCast] using Nat.lt_of_le_of_lt h.2.1 limit_lt

theorem noGrowth {b : Block} (h : b.valid) (n : Word) (allocation : Option Nat)
    (room : b.len + n.toNat ≤ b.bytes.length) :
    native b n allocation = ⟨true, b, 0⟩ := by
  unfold native
  rw [planOfBlock h, checkedPlan _ _ _ (Nat.lt_of_le_of_lt h.2.1 limit_lt), if_pos room]

theorem aboveLimit {b : Block} (h : b.valid) (n : Word) (allocation : Option Nat)
    (large : limit < b.len + n.toNat) :
    native b n allocation = ⟨false, b, 0⟩ := by
  have full := Nat.lt_of_le_of_lt h.2.1 large
  unfold native
  rw [planOfBlock h, checkedPlan _ _ _ (Nat.lt_of_le_of_lt h.2.1 limit_lt),
    if_neg (Nat.not_le_of_gt full), if_neg (Nat.not_le_of_gt large)]

theorem allocatorFailure {b : Block} (h : b.valid) (n : Word)
    (grow : b.bytes.length < b.len + n.toNat) (fits : b.len + n.toNat ≤ limit) :
    native b n none = ⟨false, b, 1⟩ := by
  unfold native
  rw [planOfBlock h, checkedPlan _ _ _ (Nat.lt_of_le_of_lt h.2.1 limit_lt),
    if_neg (Nat.not_le_of_gt grow), if_pos fits]

theorem allocatorSuccess {b : Block} (h : b.valid) (n : Word) (fresh : Nat)
    (grow : b.bytes.length < b.len + n.toNat) (fits : b.len + n.toNat ≤ limit) :
    ∃ next, b.bytes.length < next ∧ b.len + n.toNat ≤ next ∧ next ≤ limit ∧
      native b n (some fresh) = ⟨true, b.reallocated next fresh, 1⟩ := by
  let next := if b.bytes.length ≤ limit / 2 ∧ b.bytes.length * 2 > b.len + n.toNat
    then b.bytes.length * 2 else b.len + n.toNat
  have plan : interpPlan b.len b.bytes.length n.toNat = .request next :=
    (allocationIff ..).mpr ⟨grow, fits, rfl⟩
  obtain ⟨larger, enough, bounded⟩ := requestBounds plan
  refine ⟨next, larger, enough, bounded, ?_⟩
  unfold native
  rw [planOfBlock h, plan]

theorem zeroCapacity (ptr : Option Nat) (n : Word) (fresh : Nat)
    (positive : 0 < n.toNat) (fits : n.toNat ≤ limit) :
    native ⟨ptr, 0, []⟩ n (some fresh) =
      ⟨true, ⟨some fresh, 0, List.replicate n.toNat 0⟩, 1⟩ := by
  have h : (Block.mk ptr 0 []).valid := by simp [Block.valid]
  unfold native
  rw [planOfBlock h, checkedPlan _ _ _ (Nat.lt_of_le_of_lt h.2.1 limit_lt)]
  simp [Block.reallocated, Block.copyCount, fits, Nat.not_le_of_gt positive]

run_cmd do
  checkNativeProofAxioms ``agree
  checkNativeProofAxioms ``allocationIff
  checkNativeProofAxioms ``requestBounds
  checkNativeProofAxioms ``overflowRefused
  checkNativeProofAxioms ``copyBytes
  checkNativeProofAxioms ``refinement
  checkNativeProofAxioms ``failureUnchanged
  checkNativeProofAxioms ``interpContract
  checkNativeProofAxioms ``nativeContract
  checkNativeProofAxioms ``noGrowth
  checkNativeProofAxioms ``aboveLimit
  checkNativeProofAxioms ``allocatorFailure
  checkNativeProofAxioms ``allocatorSuccess
  checkNativeProofAxioms ``zeroCapacity

end NativeProof.ByteReserve
