import ProvenanceHistory
import ArenaRecord

/-!
Compare the generated grants and releases with the normalized C runs.
The only fixture data consumed on the generating side are the table
inputs, supplied argument descriptors and their backing bytes. Rewrite
the intermediate logical results using the proved Core execution.
-/
namespace NativeProof.ProvenanceObserved
open TableReplay (replay reports inputs Input Report)
open ProvenanceOrder (Op)
open ProvenanceOwners (Owner)
open ProvenancePlan (compute schedule)
open ProvenanceBook (emit fits)
open ProvenanceSlab (place)
open PayloadFixture (bank supply)

private theorem take {t : HistoryTable.TableState} {xs : List Input} {rs : List Report}
    (ok : replay t xs = some rs) (k : Nat) : replay t (xs.take k) = some (rs.take k) := by
  induction xs generalizing t rs k with
  | nil => cases Option.some.inj ok; simp only [List.take_nil]; rfl
  | cons x xs ih =>
    simp only [replay, TableReplay.execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok
    obtain ⟨r, head, tail, rest, rfl⟩ := ok
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, replay, TableReplay.execute, head,
        Option.bind_eq_bind, Option.bind_some, ih rest k]
      rfl

def expected (k : Nat) : Option (List Arena.Event) :=
  ArenaRecord.cleanup[k]?.map (fun stop => (ArenaRecord.calls.take k).flatten ++ stop)

private def prefixPlan (k : Nat) := schedule supply 0 (inputs.take k) (reports.take k)

theorem peak :
    (schedule supply 0 inputs reports).any (fits bank 18 384 0) = true ∧
    (schedule supply 0 inputs reports).any (fits bank 17 384 0) = false ∧
    (schedule supply 0 inputs reports).any (fits bank 80 383 0) = false := by decide +kernel

private theorem checked : ∀ k ∈ List.range 36,
    (prefixPlan k).any (fits bank 80 384 0) = true ∧
    (prefixPlan k).bind (emit bank place 0 []) = expected k := by decide +kernel

theorem every (k : Nat) (le : k ≤ 35) :
    (compute supply 0 (inputs.take k)).any (fits bank 80 384 0) = true ∧
    (compute supply 0 (inputs.take k)).bind (emit bank place 0 []) = expected k := by
  rw [compute, take TableReplay.confirmed, Option.bind_some]
  exact checked k (List.mem_range.mpr (by omega))

private theorem supplied {n : Nat} {xs : List Input}
    (ready : PayloadInput.Ready bank supply n xs) (k : Nat) :
    PayloadInput.Ready bank supply n (xs.take k) ∧
    ∃ rest, PayloadInput.pending supply n xs =
      PayloadInput.pending supply n (xs.take k) ++ rest := by
  induction xs generalizing n k with
  | nil => rw [List.take_nil]; exact ⟨ready, [], rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨trivial, _, rfl⟩
    | succ k =>
      obtain ⟨tail, rest, split⟩ := ih ready.2.2 k
      refine ⟨⟨ready.1, ready.2.1, tail⟩, rest, ?_⟩
      rw [List.take_succ_cons, PayloadInput.pending, PayloadInput.pending, split, List.append_assoc]

-- Derive acceptance from the table and the placement theorem. The
-- equality with the recorded events is only used at the final step.
theorem generated (k : Nat) (le : k ≤ 35) :
    ∃ es high, ProvenanceHistory.realizes bank supply 0 (inputs.take k) 80 384 place = some es ∧
      Arena.run Arena.empty es = some ⟨high, []⟩ ∧ ProvenanceHistory.Retires es ∧
      ArenaBytes.allowed ArenaBytes.blank es ∧
      es.foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank ∧
      expected k = some es := by
  obtain ⟨ready, rest, split⟩ := supplied PayloadFixture.ready k
  have unique := PayloadFixture.unique
  rw [split, PayloadPool.names, List.filterMap_append] at unique
  have keys : ∀ x ∈ inputs, HistoryTable.keyOK x.key := by
    unfold HistoryTable.keyOK
    decide +kernel
  obtain ⟨room, same⟩ := every k le
  obtain ⟨_, _, rs, _, ops, es, high, replayed, _, _, _, scheduleOk, _, emitted,
    realized, ran, gone, allowed, empty⟩ :=
    ProvenanceHistory.complete (fun x hx => keys x (List.mem_of_mem_take hx)) ready
      (List.nodup_append.mp unique).1 (fun _ => none) (fun _ _ => rfl)
      ProvenanceSlab.supplies room
  refine ⟨es, high, realized, ran, gone, allowed, empty, ?_⟩
  rw [← same, compute, replayed, Option.bind_some, scheduleOk, Option.bind_some, emitted]

theorem tight :
    ProvenanceHistory.realizes bank supply 0 inputs 17 384 place = none ∧
    ProvenanceHistory.realizes bank supply 0 inputs 80 383 place = none := by
  constructor <;> apply ProvenanceHistory.exhausted <;>
    rw [compute, TableReplay.confirmed, Option.bind_some]
  · exact peak.2.1
  · exact peak.2.2

-- Reuse of an address does not transfer a binding from the old name.
-- A different extent does not authorize a bucket free either.
private def nine := Owner.payload 9
private def eleven := Owner.payload 11
private def retry := [Op.grant nine, .free nine, .grant eleven]

theorem controls :
    emit bank place 0 [] (retry ++ [.free nine]) = none ∧
    emit bank place 0 [] (retry ++ [.free eleven]) =
      some [.grant ⟨1, 384, 1⟩, .free ⟨1, 384, 1⟩, .grant ⟨2, 384, 1⟩, .free ⟨2, 384, 1⟩] ∧
    emit bank place 0 [] [.grant nine, .grant nine, .free nine, .free nine] = none ∧
    emit bank place 0 [] [.grant (.bucket 9 48), .free (.bucket 9 47)] = none ∧
    emit bank place 0 [] [.grant (.bucket 9 1), .free nine] = none ∧
    emit bank place 0 [] [.grant nine] = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``peak
  checkNativeProofAxioms ``every
  checkNativeProofAxioms ``generated
  checkNativeProofAxioms ``tight
  checkNativeProofAxioms ``controls

end NativeProof.ProvenanceObserved
