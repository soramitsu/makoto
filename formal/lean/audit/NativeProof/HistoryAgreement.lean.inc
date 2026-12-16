import CleanReplay
import HistoryRenaming
import HistoryGranted

/-!
Compose replay with all allocator answers granted and compare the two
observed ledgers. Discards are computed by executing the retrying commands,
independently of the second process or its allocator identity numbers.
-/
namespace NativeProof.HistoryAgreement
open HistoryRun HistorySequences HistoryOwnership HistoryReplay HistoryGranted HistoryRenaming
open ObservedHistory ObservedOwnership CleanReplay

theorem agreement (s : State) (l : Ledger) (xs : Attempts) (last : State)
    (ledger : Ledger) (rs : List Reply) (reqs : List (List Nat))
    (fresh : State) (clean : Ledger) (replies : List Reply) (requests : List (List Nat))
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack)
    (attempted : mixed s l xs = some (last, ledger, rs, reqs))
    (rerun : mixed s l (reset (kept xs rs)) = some (fresh, clean, replies, requests)) :
    fresh = last ∧ replies = answers rs ∧ requests = successful rs reqs ∧
    ∃ lost rename, omitted s l [] xs = some lost ∧ Matches l.issued ledger clean lost rename := by
  obtain ⟨retained, gaps, rename, replayed, log, matching⟩ :=
    projected_renaming s l xs last ledger rs reqs good keys owned attempted
  obtain ⟨tokens, same, granted, _⟩ :=
    granted_retries s l xs last ledger rs reqs good keys owned attempted
  rw [replayed] at same
  rw [granted] at rerun
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true] at same
  simp only [Option.some.injEq, Prod.mk.injEq] at rerun
  obtain ⟨rfl, rfl, rfl, rfl⟩ := rerun
  rw [← same]
  exact ⟨rfl, rfl, rfl, gaps, rename, log, matching⟩

def discarded : List Nat := [12, 10, 8, 6, 4, 1]

theorem log : omitted start zero [] inputs = some discarded := by decide +kernel

theorem paired :
    ∃ rename, Matches 0 l83 c23 discarded rename ∧
      ((numbers c23.issued).map rename).reverse = renumber := by
  have clean := projected_clean
  rw [show cleanInputs = reset (kept inputs results) by decide +kernel] at clean
  obtain ⟨_, _, _, lost, rename, observed, align⟩ :=
    agreement _ _ _ _ _ _ _ _ _ _ _ start_good confirmed.inputs initial_balance projected_execution clean
  rw [log] at observed
  cases Option.some.inj observed
  refine ⟨rename, align, ?_⟩
  rw [← align.issued]
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``agreement
  checkNativeProofAxioms ``log
  checkNativeProofAxioms ``paired

end NativeProof.HistoryAgreement
