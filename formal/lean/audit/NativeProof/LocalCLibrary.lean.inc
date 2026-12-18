import LocalCFrame
import LocalMemoryEffects

/-!
Relate the shared live byte map to the table transfer and comparison
contracts. Uninitialized and freed cells have no readable image. The
ordinary move and observed copy agree on the entire image, even if a
source byte is overwritten by the destination.
-/
namespace NativeProof.LocalCLibrary
open LocalCFrame (Cell Effect Memory Action evaluate install inside source target)
open LocalMemoryEffects (read read_known copied transferCopy rawCopy
  lookupCompare rawCompare supported beginAllowed compareAllowed bytesCompare)

def image (m : Memory) : TransferBytes.Memory := fun i =>
  match m i with
  | .byte x => some (UInt8.ofNat x.val)
  | _ => none

def data (e : Effect) : TableABI.Raw := e.reads.map (fun b => UInt8.ofNat b.val)

theorem input {m : Memory} {a : Action} {e : Effect}
    (valid : evaluate m a = some e) :
    read (image m) (source a).base (source a).size = some (data e) := by
  obtain ⟨_, rfl, initialized, _⟩ := LocalCFrame.accesses valid
  have recorded : (LocalCFrame.plan a (LocalCFrame.window m (source a))).reads =
      (LocalCFrame.window m (source a)).map LocalCFrame.value := by
    cases a <;> rfl
  have width : (data (LocalCFrame.plan a (LocalCFrame.window m (source a)))).length =
      (source a).size := by
    rw [data, recorded]
    simp [LocalCFrame.window]
  refine Eq.mp ?_ (read_known (h := image m) (p := (source a).base)
    (xs := data (LocalCFrame.plan a (LocalCFrame.window m (source a)))) ?_)
  · rw [width]
  · intro i bound
    rw [width] at bound
    obtain ⟨b, got⟩ := initialized ((source a).base+i) (by unfold inside; omega)
    rw [data, recorded]
    simp [image, LocalCFrame.window, bound, got, LocalCFrame.value]

variable {m : Memory} {d s n : Nat} {e : Effect} {overlap : Bool}

theorem moveImage (ok : evaluate m (.move d s n overlap) = some e) :
    image (install m (.move d s n overlap) e) = TransferBytes.move (image m) d s n := by
  funext i
  by_cases hit : d ≤ i ∧ i < d+n
  · obtain ⟨b, before, after⟩ := (LocalCFrame.snapshot ok).2 (i-d) (by omega)
    rw [Nat.add_sub_of_le hit.1] at after
    simp [TransferBytes.move, hit, image, before, after]
  · simp [TransferBytes.move, hit, image, LocalCFrame.install, inside, target]

theorem transfer (ok : evaluate m (.move d s n overlap) = some e)
    (dst : d ≠ 0) (start : beginAllowed s n true = true) :
    let kind := if overlap then 4 else 0
    let final := image (install m (.move d s n overlap) e)
    e.result = .address d ∧ rawCopy (image m) kind d s n = some (final,d) ∧
    transferCopy (image m) kind d s n true true =
      .done final d (.transfer kind d s n (data e) (data e)) := by
  have got : read (image m) s n = some (data e) := input ok
  have legal : supported (if overlap then 4 else 0) d s n = true := by
    have valid := (LocalCFrame.accesses ok).1
    simp [beginAllowed] at start
    cases overlap
    · simp [LocalCFrame.legal, LocalCFrame.apart, source, target] at valid
      simp [supported, dst, start]
      omega
    · simp [supported, dst, start]
  have same := (moveImage ok).trans (copied d got).1
  refine ⟨(LocalCFrame.snapshot ok).1, ?_, ?_⟩
  · simp [rawCopy, legal, got, same]
  · rw [LocalMemoryEffects.transfer_paths true start legal got]
    simp [same]

theorem compare {l r : Effect} (left : evaluate m (.load d n) = some l)
    (right : evaluate m (.load s n) = some r) (start : compareAllowed d s n = true)
    (delta : UInt8 → UInt8 → Int) :
    let result := bytesCompare delta (data l) (data r)
    rawCompare (image m) d s n delta = some (image m, result) ∧
    lookupCompare (image m) d s n delta true =
      .done (image m) result (.comparison d s n (if result = 0 then 2 else 1)) := by
  have ld : read (image m) d n = some (data l) := input left
  have rd : read (image m) s n = some (data r) := input right
  constructor
  · rw [rawCompare, ld, rd]
    rfl
  · exact LocalMemoryEffects.compare_paths delta true start ld rd

run_cmd do
  checkNativeProofAxioms ``input
  checkNativeProofAxioms ``moveImage
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``compare

end NativeProof.LocalCLibrary
