import ObservedOwnership
import HistoryReads
import ProjectedHistory

/-!
Join the separate kernel-checked Core and allocator transitions into one
run. Both executions consume the last returned snapshot on every retry.
-/
namespace NativeProof.HistoryReplay
open GetAllocation HistoryTable HistoryRun HistoryOwnership HistorySequences
open ObservedHistory ObservedOwnership

-- Any legal history from the empty store leaves room for undo. The
-- projected bodies can request storage only for the key and saved data.
-- A refusal restores both the input state and the entire token ledger.
theorem undo_after_history (xs : Attempts) (s : State) (rs : List Reply)
    (l : Ledger) (f : Nat) (keys : legal xs) (ran : run start xs = some (s, rs))
    (owned : Balanced l s.stack) :
    ∃ r next, UndoCore.linked s l f = some (r, next) ∧
      r.calls = HistoryFailure.issued (HistoryCapacity.restoreCost s.stack) f ∧
      (r.reply = .error ↔ HistoryFailure.Denied (HistoryCapacity.restoreCost s.stack) f) ∧
      (r.reply = .error → r.state = s ∧ next = l) ∧ Balanced next r.state.stack := by
  have good := (run_sound _ _ _ _ start_good keys ran).good
  have bounds := HistoryCapacity.after_many _ _ _ _ start_good keys HistoryCapacity.start_bounds ran
  obtain ⟨eligible, cost⟩ := HistoryCapacity.undo_cost s good bounds
  obtain ⟨r, next, linked, took, _, live, _⟩ := UndoCore.correct s l f good owned
  obtain ⟨calls, status⟩ := HistoryFailure.failure_iff s .undo f r good trivial took
  rw [cost] at calls status
  exact ⟨r, next, linked, calls, by simpa only [eligible, not_true_eq_false, false_or] using status,
    UndoCore.error_rollback _ _ _ _ _ good owned linked, live⟩

structure Checked (s : Snapshot) (l : Ledger) (xs : Attempts) (rs : List Reply) (reqs : List (List Nat))
    (last : Snapshot) (ledger : Ledger) : Prop where
  inputs : legal xs
  executed : run (unpack s) xs = some (unpack last, rs)
  ownership : track (unpack s) l xs = some (unpack last, ledger)
  projected : Good (unpack s) → Balanced l (unpack s).stack →
    mixed (unpack s) l xs = some (unpack last, ledger, rs, reqs)

theorem stop (s : Snapshot) (l : Ledger) : Checked s l [] [] [] s l :=
  ⟨by simp [legal], rfl, rfl, fun _ _ => rfl⟩

theorem follow {s next last : Snapshot} {l after ledger : Ledger} {cmd : Command}
    {f n : Nat} {reply : Reply} {calls born freed : List Nat} {xs : Attempts} {rs : List Reply}
    {reqs : List (List Nat)} (core : observe s cmd f = some (reply, n, next))
    (alloc : inspect s l cmd f = some (calls, born, freed, after))
    (input : allowed cmd) (rest : Checked next after xs rs reqs last ledger) :
    Checked s l ((cmd, f) :: xs) (reply :: rs) (calls :: reqs) last ledger := by
  obtain ⟨r, took, state, rfl, _⟩ := observation _ _ _ _ _ _ core
  simp [inspect, took] at alloc
  have same : advance l (event (unpack s) cmd f r.reply) = after := alloc.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact input
    · exact rest.inputs _ tail
  · simp [run, took, state, rest.executed]
  · simp [track, took, state, same, rest.ownership]
  · intro good owned
    have ran : step (unpack s) l cmd f = some (r, after) := by
      simp [step_eq _ _ _ _ good input owned, took, same]
    have balanced := balance _ _ _ _ owned (transfer _ _ _ _ good input took)
    rw [state, same] at balanced
    obtain ⟨out, ok, correct⟩ := execute_correct (unpack s) cmd f good input
    rw [took] at ok
    cases Option.some.inj ok
    have valid := correct.1
    rw [state] at valid
    simp [mixed, ran, state, rest.projected valid balanced, alloc.1]

@transitions@

theorem projected_execution :
    mixed start zero inputs = some (unpack s83, l83, results, requests) := by
  have check := confirmed.projected
  simp only [s0, l0, roundtrip] at check
  exact check start_good initial_balance

theorem execution :
    run start inputs = some (unpack s83, results) ∧
    track start zero inputs = some (unpack s83, l83) := by
  simpa only [s0, l0, roundtrip] using And.intro confirmed.executed confirmed.ownership

theorem clean_replay :
    inputs.length = 83 ∧ (kept inputs results).length = 23 ∧
    run start (kept inputs results) = some (unpack s83, answers results) ∧
    replay (model start) ((kept inputs results).map Prod.fst) =
      (model (unpack s83), answers results) := by
  have sound := run_sound _ _ _ _ start_good confirmed.inputs execution.1
  exact ⟨rfl, by decide +kernel, sound.retried, sound.snapshots⟩

theorem final_state :
    contents (unpack s83).table = contents start.table ∧ (unpack s83).stack = [] ∧
    l83.live = [] ∧ l83.released.Perm (numbers 17) ∧ l83.released.Nodup := by
  have original := origin_preserved _ _ _ _ start_good confirmed.inputs execution.1
  obtain ⟨s, rs, l, _, events, ok, unique⟩ :=
    tracked inputs start zero start_good confirmed.inputs initial_balance
  rw [execution.2] at events
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj events)
  obtain ⟨empty, all⟩ := drained _ ok
  exact ⟨original, rfl, empty, all, by simpa [ids, empty] using unique⟩

-- Also characterize a subsequent public read with either copy refused.
theorem final_get (fallback q : Bytes) (key : keyOK q) (a : ReadReserve.Answers)
    (r : ReadReserve.Observation) :
    HistoryReads.observes (unpack s83) fallback q a r ↔ SearchRead.predicted q none a = r := by
  have good := (run_sound _ _ _ _ start_good confirmed.inputs execution.1).good
  have bounds := HistoryCapacity.after_many _ _ _ _ start_good confirmed.inputs
    HistoryCapacity.start_bounds execution.1
  rw [HistoryReads.get_reply _ good bounds _ _ key, final_state.1]
  rfl

run_cmd do
  checkNativeProofAxioms ``undo_after_history
  checkNativeProofAxioms ``stop
  checkNativeProofAxioms ``follow
  checkNativeProofAxioms ``confirmed
  checkNativeProofAxioms ``projected_execution
  checkNativeProofAxioms ``execution
  checkNativeProofAxioms ``clean_replay
  checkNativeProofAxioms ``final_state
  checkNativeProofAxioms ``final_get

end NativeProof.HistoryReplay
