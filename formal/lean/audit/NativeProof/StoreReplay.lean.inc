import StoreCalls
import HistoryAgreement
import CloneCore
import ByteLoop
import MutationExecution
import FreshCore

/-!
The alphabet of external calls includes arbitrary failure indices.
Inputs only need well-formed keys and machine-word slice lengths. In
particular a representable put may still be too large for a vector.
-/
namespace NativeProof.StoreReplay
open HistoryTable HistoryRun HistorySequences HistoryOwnership HistoryReplay HistoryGranted
open HistoryCapacity HistoryRenaming StoreCalls
open ObservedHistory ObservedOwnership CleanReplay

private theorem subset (xs : Attempts) (rs : List Reply) : kept xs rs ⊆ xs := by
  induction xs generalizing rs with
  | nil => simp [kept]
  | cons item xs ih =>
    cases rs with
    | nil => simp [kept]
    | cons r rs =>
      intro y hy
      rw [kept] at hy
      split at hy
      · exact List.mem_cons_of_mem _ (ih rs hy)
      · rcases List.mem_cons.mp hy with rfl | tail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih rs tail)

def methods : Methods := ⟨CloneCore.fromSlice, CloneCore.key, ByteLoop.start, MutationExecution.run⟩

theorem agree : StoreCalls.Agrees methods :=
  ⟨CloneCore.converted, CloneCore.cloned, ByteLoop.control, MutationExecution.agrees⟩

-- The two published projections of key construction agree on status,
-- payload and every issued reservation, including an empty key.
theorem same_key (k : GetAllocation.Bytes) (f : Nat) (ok : keyOK k) :
    CloneCore.fromSlice k f = EditLibrary.key k f := by
  rw [CloneCore.converted k f ok, EditLibrary.key_result]

theorem retries (s : State) (l : Ledger) (xs : Attempts)
    (good : Good s) (bounds : ReachableBounds s) (owned : Balanced l s.stack)
    (keys : legal xs) (sizes : xs.all (fun x => admissible x.1) = true) :
    ∃ last ledger rs requests clean lost rename,
      StoreCalls.run methods s l xs = some (last, ledger, rs, requests) ∧
      budgets s xs = some requests ∧ Corresponds s xs last rs ∧
      StoreCalls.run methods s l (reset (kept xs rs)) =
        some (last, clean, answers rs, successful rs requests) ∧
      omitted s l [] xs = some lost ∧ Matches l.issued ledger clean lost rename ∧
      (ids ledger ++ ledger.released).Nodup ∧ (ids clean ++ clean.released).Nodup := by
  obtain ⟨last, ledger, rs, requests, original⟩ := all_attempts xs s l good keys owned
  obtain ⟨clean, _, granted, cleanUnique⟩ :=
    granted_retries _ _ _ _ _ _ _ good keys owned original.projected
  obtain ⟨_, _, _, lost, rename, log, aligned⟩ :=
    HistoryAgreement.agreement _ _ _ _ _ _ _ _ _ _ _ good keys owned original.projected granted
  have legalAgain : legal (reset (kept xs rs)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact keys x (subset xs rs hx)
  have fitsAgain : (reset (kept xs rs)).all (fun x => admissible x.1) = true := by
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.all_eq_true.mp sizes x (subset xs rs hx)
  refine ⟨last, ledger, rs, requests, clean, lost, rename, ?_, original.exactRequests,
          run_sound _ _ _ _ good keys original.abstractRun, ?_, log, aligned,
          unique _ _ original.owned, cleanUnique⟩
  · rw [histories agree _ _ _ good bounds owned keys sizes, original.projected]
  · rw [histories agree _ _ _ good bounds owned legalAgain fitsAgain, granted]

-- Start with the projected constructor in both runs.
def execute (xs : Attempts) := FreshCore.store.bind (fun s => StoreCalls.run methods s zero xs)

theorem initialized (xs : Attempts) : execute xs = StoreCalls.run methods start zero xs := by
  rw [execute, FreshCore.store_eq]
  rfl

-- A user of the empty store only supplies the keys and slice lengths.
-- The snapshot reference has no buckets, allocation policy or depth.
theorem from_empty (xs : Attempts) (keys : legal xs)
    (sizes : xs.all (fun x => admissible x.1) = true) :
    ∃ last ledger rs requests clean lost rename,
      execute xs = some (last, ledger, rs, requests) ∧
      budgets start xs = some requests ∧
      replay (model start) ((kept xs rs).map Prod.fst) = (model last, answers rs) ∧
      execute (reset (kept xs rs)) =
        some (last, clean, answers rs, successful rs requests) ∧
      omitted start zero [] xs = some lost ∧ Matches 0 ledger clean lost rename ∧
      (ids ledger ++ ledger.released).Nodup ∧ (ids clean ++ clean.released).Nodup := by
  simp only [initialized]
  obtain ⟨last, ledger, rs, requests, clean, lost, rename, ran, predicted, sound, rest⟩ :=
    retries start zero xs start_good start_bounds initial_balance keys sizes
  exact ⟨last, ledger, rs, requests, clean, lost, rename, ran, predicted, sound.snapshots, rest⟩

theorem observed :
    execute inputs = some (unpack s83, l83, results, requests) ∧
    execute cleanInputs =
      some (unpack s83, c23, cleanReplies, cleanRequests) := by
  simp only [initialized]
  constructor
  · rw [histories agree _ _ _ start_good start_bounds initial_balance confirmed.inputs
      (by decide +kernel), projected_execution]
  · rw [histories agree _ _ _ start_good start_bounds initial_balance cleanConfirmed.inputs
      (by decide +kernel), projected_clean]

run_cmd do
  checkNativeProofAxioms ``agree
  checkNativeProofAxioms ``same_key
  checkNativeProofAxioms ``retries
  checkNativeProofAxioms ``initialized
  checkNativeProofAxioms ``from_empty
  checkNativeProofAxioms ``observed

end NativeProof.StoreReplay
