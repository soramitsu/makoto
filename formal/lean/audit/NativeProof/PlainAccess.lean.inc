import PlainLayout
import PlainTrace

/-!
Connect the untagged descriptor cells and each byte loaded by the
accessor to the live state at the observed allocation count. The
pointer is resolved in the physical heap. The serial comes from the
predicted operand, never from a field of the observed vector.
-/
namespace NativeProof.PlainAccess
open Arena (Block State Good)
open PlainTrace (Cell Frame Sample Checked Key Byte AtEntry Operand)
open PlainPlan (Row)
open PlainLayout (heap base)
open PayloadFixture (bank)

def value (s : State) (ptr j : Nat) : Option Int := do
  let data ← heap s bank ptr
  let b ← data[j]?
  return b.toNat

variable {s : State} {p j k : Nat} {r : Row} {f : Frame} {d : Cell}
  {byte : Int} {pos : Option Nat}

theorem payload (ok : Good s) (key : Key s p d) (positive : p ≠ 0) :
    ∃ b ∈ s.live, b.serial = p ∧ d.ptr = b.base ∧ d.len = b.size ∧ d.cap = b.size ∧
      PlainLayout.Resident s bank p ∧ base s p = d.ptr ∧ heap s bank d.ptr = bank p := by
  rw [Key, if_neg positive] at key
  obtain ⟨⟨b, live, rfl, ptr, size⟩, full, stored⟩ := key
  exact ⟨b, live, rfl, ptr.symm, full.trans size.symm, size.symm,
    ⟨b, live, rfl, stored.trans (congrArg some size.symm)⟩,
    (PlainLayout.address ok live).trans ptr, by rw [← ptr, PlainLayout.resolve ok live]⟩

theorem words (ok : Good s) (key : Key s p d) :
    PlainEdit.translate (base s) (TableABI.pack p d.len d.cap) =
      TableABI.pack d.ptr d.len d.cap := by
  by_cases zero : p = 0
  · rw [Key, if_pos zero] at key
    rw [zero, key.1, key.2.1, key.2.2]
    rfl
  obtain ⟨b, live, serial, _, _, cap, _, same, _⟩ := payload ok key zero
  obtain ⟨_, _, pos, bound⟩ := (ok.checked _ live).1
  have nonzero : d.cap ≠ 0 := by omega
  have bounds : ∀ id ∈ PayloadFixture.entries.map Prod.fst,
      id < 2^64 ∧ ((bank id).getD []).length ≤ ByteReserve.limit := by decide +kernel
  rw [Key, if_neg zero] at key
  obtain ⟨data, found, size⟩ := Option.map_eq_some_iff.mp key.2.2
  have mem : p ∈ PayloadPool.names (PayloadInput.pending PayloadFixture.supply 0 TableReplay.inputs) :=
    Decidable.byContradiction fun miss => by rw [PayloadFixture.outside p miss] at found; contradiction
  rw [PayloadFixture.ordered] at mem
  obtain ⟨fit, small⟩ := bounds _ mem
  rw [found, Option.getD_some, size] at small
  rw [PlainEdit.translate, PayloadC.name fit small, if_neg nonzero]
  simp only [TableABI.pack, List.drop_left' (show (TableABI.word 8 p).length = 8 from rfl), same]

abbrev Loaded (s : State) (p : Nat) (d : Cell) (j : Nat) (byte : Int) :=
  ∃ b ∈ s.live, b.serial = p ∧ b.base = d.ptr ∧ b.size = d.cap ∧ j < d.len ∧
    ArenaLifetime.access s b j 1 = some (d.ptr + j) ∧ d.ptr + j < 2^64 ∧
    value s d.ptr j = some byte ∧
    ∀ a ∈ s.live, Arena.Contains a (d.ptr+j) → a = b

theorem loaded (ok : Good s) (read : Byte s p j d byte) : Loaded s p d j byte := by
  obtain ⟨key, positive, inside, actual⟩ := read
  obtain ⟨b, live, serial, ptr, len, cap, _, _, stored⟩ := payload ok key positive
  have room := (ok.checked _ live).1.2.2.2
  have fit : j + 1 ≤ b.size := by omega
  refine ⟨b, live, serial, ptr.symm, cap.symm, inside, ?_, by omega, ?_, ?_⟩
  · simp [ArenaLifetime.access, live, fit, ptr]
  · unfold value
    rw [stored]
    exact actual
  · exact fun a ha h => Arena.unique ok ha live h (by unfold Arena.Contains; omega)

abbrev Source (s : State) (r : Row) (f : Frame) (pos : Option Nat) (p : Nat) (d : Cell) :=
  match pos with
  | none => p = r.query ∧ d = f.query ∧ PlainTrace.Stack s d.addr 24
  | some i => i < r.len ∧ ∃ b ∈ s.live, b.serial = r.buffer ∧
      ArenaLifetime.access s b (i*48) 48 = some d.addr

theorem read (ok : Good s) (row : Checked s r f)
    (target : r.uses[k]? = some (.read pos p j byte)) :
    ∃ d, f.data[k]? = some (.read d j byte) ∧ Source s r f pos p d ∧
      PlainEdit.translate (base s) (TableABI.pack p d.len d.cap) =
        TableABI.pack d.ptr d.len d.cap ∧ Loaded s p d j byte := by
  obtain ⟨sample, hit, checked⟩ := PlainTrace.paired row target
  cases sample with
  | probe => contradiction
  | read d offset actual =>
    simp only [PlainTrace.test, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨whereFrom, rfl, rfl, used⟩ := checked
    refine ⟨d, hit, ?_, words ok used.1, loaded ok used⟩
    cases pos with
    | none =>
      obtain ⟨query, same⟩ := of_decide_eq_true whereFrom
      exact ⟨query, same, by rw [same]; exact row.2.1⟩
    | some i =>
      have entry : AtEntry r f i d := of_decide_eq_true whereFrom
      obtain ⟨b, live, serial, _, access, _⟩ := PlainTrace.located ok row.2.2.2.1 entry
      exact ⟨entry.1, b, live, serial, access⟩

theorem probe (ok : Good s) (row : Checked s r f)
    (target : r.uses[k]? = some (.probe j p)) :
    ∃ d, f.data[k]? = some (.probe f.selected.ptr r.len r.cap j d) ∧
      Source s r f (some j) p d ∧
      PlainEdit.translate (base s) (TableABI.pack p d.len d.cap) =
        TableABI.pack d.ptr d.len d.cap := by
  obtain ⟨sample, hit, checked⟩ := PlainTrace.paired row target
  cases sample with
  | read => contradiction
  | probe ptr len cap i d =>
    simp only [PlainTrace.test, decide_eq_true_eq] at checked
    obtain ⟨rfl, rfl, rfl, rfl, entry, key⟩ := checked
    obtain ⟨b, live, serial, _, access, _⟩ := PlainTrace.located ok row.2.2.2.1 entry
    exact ⟨d, hit, ⟨entry.1, b, live, serial, access⟩, words ok key⟩

run_cmd do
  checkNativeProofAxioms ``payload
  checkNativeProofAxioms ``words
  checkNativeProofAxioms ``loaded
  checkNativeProofAxioms ``read
  checkNativeProofAxioms ``probe

end NativeProof.PlainAccess
