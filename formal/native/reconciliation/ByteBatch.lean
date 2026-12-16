import ColumnMemory
import Wrapper

/-!
A byte-backed batch machine. The selected count, column bases and starting
index suffice to fetch each row. The backing list appears only in proofs.
A memory snapshot may depend on both the index and the current accumulator.
-/
namespace NiuePay.A64.ColumnMemory
open NiuePay.Batch

def sliceLengths (count : Word) : Lengths :=
  ⟨count, count, count, count, count, count, count, count⟩

/-- Out-of-slice heads are stuck even if bytes beyond the slice are readable. -/
def fetchRow (m : Memory) (base : Bases) (lo count i : Word) : Option Row :=
  if i.toNat < count.toNat then readRow m base lo i else none

def byteMachine (boot : List Nat → Lengths → Totals → Result)
    (loop : List Nat → Lengths → Word → Totals → Row → Result)
    (bytes : List Nat) (slice : Lengths) (initial : Totals)
    (snapshot : Word → Totals → Memory) (base : Bases) (lo : Word) :
    Machine Totals (Phase Totals) where
  next
    | .entry => ((readWords bytes).bind fun w => boot w slice initial).map Exit.phase
    | .head i t => ((readWords bytes).bind fun w =>
        (fetchRow (snapshot i t) base lo slice.kind i).bind fun r =>
          loop w slice i t r).map Exit.phase
    | .returned _ => none
  head h i t := h = .head i t
  observe
    | .returned out => some out
    | _ => none

variable {m : Memory} {base : Bases} {n : Lengths} {rows : List Row} {lo hi : Word}

theorem sliceSize (backing : Backing m base n rows) (good : validRange n lo hi) :
    (selection rows lo hi).length = (sliceLengths (hi - lo)).kind.toNat := by
  have high := good.2.2.1
  change _ = (hi - lo).toNat
  rw [selection, List.length_take, List.length_drop, backing.size,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr good.1), Nat.min_eq_left (by omega)]

theorem sliceShape (good : validRange n lo hi) : (sliceLengths (hi - lo)).valid := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change (hi - lo).toNat ≤ 65535
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr good.1)]
  exact good.2.1

theorem sliceLengths_eq (backing : Backing m base n rows) (good : validRange n lo hi) :
    chunkLengths (selection rows lo hi) = sliceLengths (hi - lo) := by
  have size : (selection rows lo hi).length = (hi - lo).toNat := sliceSize backing good
  rw [chunkLengths, size, BitVec.ofNat_toNat]
  rfl

theorem fetchRow_eq (backing : Backing m base n rows) (good : validRange n lo hi)
    {mem : Memory} (i : Word)
    (stable : i.toNat < (hi - lo).toNat → Backing mem base n rows) :
    fetchRow mem base lo (hi - lo) i = (selection rows lo hi)[i.toNat]? := by
  unfold fetchRow
  split
  · rename_i lt
    obtain ⟨_, reads⟩ := selectedRow (stable lt) good lt
    exact reads.read.trans reads.selected.symm
  · rename_i limit
    exact (List.getElem?_eq_none (by rw [sliceSize backing good]; exact Nat.le_of_not_gt limit)).symm

variable (boot : List Nat → Lengths → Totals → Result)
    (loop : List Nat → Lengths → Word → Totals → Row → Result)
    (bytes : List Nat) (initial : Totals)

/-- Equality on every phase, including malformed instruction streams,
empty ranges, out-of-range indices and already returned states. -/
theorem byteMachine_snapshots (backing : Backing m base n rows) (good : validRange n lo hi)
    {snapshot : Word → Totals → Memory}
    (stable : ∀ i : Word, ∀ t, i.toNat < (hi - lo).toNat → Backing (snapshot i t) base n rows) :
    byteMachine boot loop bytes (sliceLengths (hi - lo)) initial snapshot base lo =
      machineFor boot loop bytes (sliceLengths (hi - lo)) initial (selection rows lo hi) := by
  unfold byteMachine machineFor
  congr 1
  · funext phase
    cases phase with
    | entry => rfl
    | head i t =>
      have lookup := fetchRow_eq backing good i (stable i t)
      simp only [show (sliceLengths (hi - lo)).kind = hi - lo from rfl, lookup]
    | returned => rfl

theorem byteMachine_eq (backing : Backing m base n rows) (good : validRange n lo hi) :
    byteMachine boot loop bytes (sliceLengths (hi - lo)) initial (fun _ _ => m) base lo =
      machineFor boot loop bytes (sliceLengths (hi - lo)) initial (selection rows lo hi) :=
  byteMachine_snapshots boot loop bytes initial backing good (fun _ _ _ => backing)

theorem byteMachine_afterWrites (backing : Backing m base n rows) (good : validRange n lo hi)
    {snapshot : Word → Totals → Memory} {layout : Layout} {tp sp : Word}
    (writes : ∀ i : Word, ∀ t, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i t) base n layout tp sp) :
    byteMachine boot loop bytes (sliceLengths (hi - lo)) initial snapshot base lo =
      machineFor boot loop bytes (sliceLengths (hi - lo)) initial (selection rows lo hi) :=
  byteMachine_snapshots boot loop bytes initial backing good
    (fun i t lt => afterWrites backing (writes i t lt))

/-- Accept the linked wrapper's guard directly. This is the exact list
and count passed by the checked-call relation. -/
theorem byteMachine_wrapper (backing : Backing m base n rows) {count : Word}
    (guard : wrapper n lo hi = some count) :
    byteMachine boot loop bytes (sliceLengths count) initial (fun _ _ => m) base lo =
      machineFor boot loop bytes (sliceLengths count) initial
        ((rows.drop lo.toNat).take count.toNat) := by
  rw [wrapperGuard] at guard
  split at guard
  · rename_i good
    cases Option.some.inj guard
    have eq := byteMachine_eq boot loop bytes initial backing good
    rw [selection, ← BitVec.toNat_sub_of_le (BitVec.le_def.mpr good.1)] at eq
    exact eq
  · contradiction

#print axioms byteMachine_eq
#print axioms byteMachine_afterWrites
#print axioms byteMachine_wrapper
end NiuePay.A64.ColumnMemory
