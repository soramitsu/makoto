import PayloadInput
import PayloadPool

/-!
Reserve the payload blocks of the direct-call fixture. The numbers in
this table are allocation serials. A later copy of identical bytes
receives a different identity. The input bank excludes bucket buffers.
-/
namespace NativeProof.PayloadFixture
open GetAllocation (Bytes)
open TableReplay (inputs Input)
open PayloadC (Raw)
open PayloadInput (Ready pending)
open PayloadPool (names)

def entries : List (Nat × Raw) := [
  @entries@]

def bank : GrowHeap.Heap := fun p => entries.lookup p

-- Each supplied argument has an allocation serial and a byte count.
-- The harness sets capacity to length, even for a present empty value.
abbrev Shape := Nat × Nat
abbrev Arguments := Shape × Option Shape

def arguments : List Arguments := [
  @arguments@]

private def descriptor (a : Shape) := TableABI.pack a.1 a.2 a.2

def supply : TableHistory.Supply := fun n _ =>
  let a := arguments[n]?.getD ((0, 0), none)
  ⟨descriptor a.1, descriptor (a.2.getD (0, 0))⟩

private def valid (v : Bytes) (a : Shape) : Bool :=
  let raw := (bank a.1).getD []
  decide (a.1 < 2^64 ∧ a.2 ≤ ByteReserve.limit ∧
    ((a.2 = 0 ∧ a.1 = 0 ∧ v = []) ∨
     (a.2 ≠ 0 ∧ a.1 ≠ 0 ∧ bank a.1 = some raw ∧ raw.length = a.2 ∧
       v = raw.map (fun x => (x.toNat : Int)))))

private theorem stored {v : Bytes} {a : Shape} (ok : valid v a = true) :
    TableABI.Stored bank v (descriptor a) := by
  unfold valid at ok
  dsimp only at ok
  obtain ⟨fit, limit, data⟩ := of_decide_eq_true ok
  refine ⟨a.1, a.2, a.2, rfl, fit, Nat.le_refl _, limit, ?_⟩
  rcases data with ⟨empty, _, nil⟩ | ⟨used, nonzero, ptr, width, value⟩
  · exact .inl ⟨empty, nil⟩
  · refine .inr ⟨used, nonzero, _, ptr, width, ?_⟩
    rw [List.take_of_length_le (Nat.le_of_eq width), value]

private def checkArgs (n : Nat) : List Input → Bool
  | [] => decide (n = arguments.length)
  | x :: xs =>
    let a := arguments[n]?.getD ((0, 0), none)
    valid x.key a.1 && (match x.value, a.2 with
      | none, none => true
      | some v, some b => valid v b
      | _, _ => false) && checkArgs (n+1) xs

private theorem setup {xs : List Input} {n : Nat} (checked : checkArgs n xs = true) :
    Ready bank supply n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    simp only [checkArgs, Bool.and_eq_true] at checked
    obtain ⟨⟨key, value⟩, later⟩ := checked
    refine ⟨stored key, ?_, ih later⟩
    unfold TableABI.Supplied
    cases eq : x.value with
    | none => trivial
    | some v =>
      refine ⟨stored key, ?_⟩
      rw [eq] at value
      unfold supply
      dsimp only
      cases given : (arguments[n]?.getD ((0, 0), none)).2 with
      | none => simp [given] at value
      | some b =>
        rw [given] at value
        exact stored value

theorem ready : Ready bank supply 0 inputs := setup (by decide +kernel)

theorem ordered : names (pending supply 0 inputs) = entries.map Prod.fst := by decide +kernel

theorem unique : (names (pending supply 0 inputs)).Nodup := by
  rw [ordered]
  decide +kernel

theorem outside : ∀ p, p ∉ names (pending supply 0 inputs) → bank p = none := by
  rw [ordered]
  intro p absent
  apply List.lookup_eq_none_iff.mpr
  intro item mem
  exact bne_iff_ne.mpr (fun same => absent (same.symm ▸ List.mem_map_of_mem mem))

theorem totals :
    arguments.length = 35 ∧ entries.length = 43 ∧
    (entries.map fun item => item.2.length).sum = 72 := by decide +kernel

-- Calls seven and eight insert the same key, first with a refusal and
-- then successfully. Reusing the first key owner passes the byte test.
private def shared : TableHistory.Supply := fun n x =>
  if n = 7 then { supply n x with key := (supply 6 x).key } else supply n x

theorem alias :
    TableABI.read bank (supply 6 TableReplay.x7).key = some [97] ∧
    TableABI.read bank (supply 7 TableReplay.x8).key = some [97] ∧
    TableABI.read bank (shared 7 TableReplay.x8).key = some [97] ∧
    ¬(names (pending shared 0 inputs)).Nodup := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``ready
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``alias

end NativeProof.PayloadFixture
