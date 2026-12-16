import HistoryReplay

/-!
A second process runs from the empty store with no injected failures.
Check its snapshots and allocator observations before comparing the runs.
The release lists in Ledger are newest first. Reverse both for time order.
-/
namespace NativeProof.CleanReplay
open GetAllocation HistoryTable HistoryRun HistoryOwnership HistorySequences
open ObservedHistory ObservedOwnership HistoryReplay

@transitions@

theorem projected_clean :
    mixed start zero cleanInputs = some (unpack s83, c23, cleanReplies, cleanRequests) := by
  have check := cleanConfirmed.projected
  simp only [s0, roundtrip] at check
  exact check start_good initial_balance

theorem same_successes :
    cleanInputs = kept inputs results ∧ cleanReplies = answers results ∧
    cleanRequests = successful results requests ∧
    cleanRequests.flatten.length = 60 ∧ cleanRequests.flatten.sum = 1346 := by decide +kernel

-- The map is indexed by one-based serial numbers. A missing entry maps to
-- zero, which cannot occur in the observed permutation of released IDs.
def originalId : Nat → Nat
  | 0 => 0
  | n + 1 => (renumber[n]?).getD 0

theorem same_releases :
    l83.issued = 17 ∧ c23.issued = 11 ∧ c23.live = [] ∧
    c23.released.Nodup ∧ c23.released.reverse = [2,11,10,9,8,7,6,5,4,3,1] ∧
    renumber = [2,3,5,7,9,11,13,14,15,16,17] ∧
    l83.released.reverse.filter (fun n => !renumber.contains n) = [1,4,6,8,10,12] ∧
    l83.released.reverse.filter (fun n => renumber.contains n) =
      c23.released.reverse.map originalId := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``cleanConfirmed
  checkNativeProofAxioms ``projected_clean
  checkNativeProofAxioms ``same_successes
  checkNativeProofAxioms ``same_releases

end NativeProof.CleanReplay
