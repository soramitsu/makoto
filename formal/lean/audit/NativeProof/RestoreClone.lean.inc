import RestoreCost
import audit.NativeProof.ByteCopy

/-!
A clone starts from an empty destination. ReadReserve supplies the result
and attempt count of the 64-bit reserve operation. ByteCopy supplies the
bytes written on success, for every representable source slice.
-/
namespace NativeProof.RestoreClone
open GetAllocation HistoryRun ByteReserve
open RestoreCost (paid asked)

-- Success carries an address token in the reserve model.
def answer (f : Nat) : Option Nat := if f = 1 then none else some 1

def clone (k : Bytes) (f : Nat) : Option Bytes × List Nat :=
  if k.length < 2^64 then
    let r := ReadReserve.reserve k.length (answer f)
    (if r.1 then some k else none, List.replicate r.2 k.length)
  else (none, [])

theorem cloned (k : Bytes) (f : Nat) :
    clone k f = (if paid (bulk k) f then some k else none, asked (bulk k) f) := by
  unfold clone
  split
  next fits =>
    rw [ReadReserve.fresh _ _ fits]
    by_cases empty : k.length = 0
    · simp [ReadReserve.cost, empty, bulk, paid, asked]
    by_cases size : k.length ≤ limit
    · cases f with
      | zero => simp [bulk, paid, asked, ReadReserve.cost, empty, size, answer]
      | succ n =>
        cases n <;> simp [bulk, paid, asked, ReadReserve.cost, empty, size, answer]
    · simp [bulk, paid, asked, ReadReserve.cost, empty, size]
  next tooLong =>
    have nonempty : k.length ≠ 0 := by omega
    have size : ¬ k.length ≤ limit := by unfold limit; omega
    simp [bulk, paid, asked, ReadReserve.cost, nonempty, size]

-- A guard fault in the native copy is distinct from allocator refusal.
def physical (src : List UInt8) (f : Nat) : Option (Option Bytes × List Nat) := do
  let r := native ⟨none, 0, []⟩ (BitVec.ofNat 64 src.length) (answer f)
  let requests := List.replicate r.attempts src.length
  if r.ok then
    let (b, _) ← ByteCopy.nativeCopy r.state src
    return (some (ByteCopy.values (b.bytes.take b.len)), requests)
  else return (none, requests)

theorem fromBytes (src : List UInt8) (f : Nat) (fits : src.length < 2^64) :
    physical src f = some (clone (ByteCopy.values src) f) := by
  have len : (ByteCopy.values src).length = src.length := by simp [ByteCopy.values]
  have count : (BitVec.ofNat 64 src.length).toNat = src.length := Nat.mod_eq_of_lt fits
  simp only [physical, clone, len, if_pos fits, ReadReserve.reserve]
  cases ok : (native ⟨none, 0, []⟩ (BitVec.ofNat 64 src.length) (answer f)).ok with
  | false => rfl
  | true =>
    have stored := (ByteCopy.freshRead none src _ (answer f) count ok).2
    simp [stored]

-- Every key admitted by the table invariant has a concrete byte
-- representation. This covers the saved key of every nonempty undo.
theorem fromKey (k : Bytes) (f : Nat) (ok : HistoryTable.keyOK k) :
    ∃ src, ByteCopy.values src = k ∧ src.length < 2^64 ∧
      physical src f = some (clone k f) := by
  let src := k.map fun i => UInt8.ofNat i.toNat
  have fit : src.length < 2^64 := by simpa [src] using ok.2
  have values : ByteCopy.values src = k := by
    simp only [ByteCopy.values, src, List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    · intro i hi
      have bound := ok.1 i hi
      change (((UInt8.ofNat i.toNat).toNat : Nat) : Int) = i
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact Int.toNat_of_nonneg bound.1
  exact ⟨src, values, fit, by rw [fromBytes src f fit, values]⟩

run_cmd do
  checkNativeProofAxioms ``fromKey
  checkNativeProofAxioms ``cloned
  checkNativeProofAxioms ``fromBytes

end NativeProof.RestoreClone
